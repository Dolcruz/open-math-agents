#!/usr/bin/env python3
"""Check Lean import-header order without importing or compiling Lean modules.

Python 3.10+, standard library only.  `check_source` is also a callable API.
This is a lexical preflight, not a Lean parser, elaborator, or axiom checker.
The header shape follows Lean 4.33.1's Lean/Parser/Module/Syntax.lean.
"""

from __future__ import annotations

import argparse
from bisect import bisect_right
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import sys
from typing import Any


SCOPE = "Lean import-header order only; full Lean compilation is still required."


@dataclass(frozen=True)
class Token:
    kind: str
    value: str
    start: int
    end: int


class LexicalError(Exception):
    def __init__(self, code: str, message: str, offset: int):
        super().__init__(message)
        self.code, self.offset = code, offset


def _id_start(char: str) -> bool:
    return char == "_" or char.isalpha() or char == "«"


def _id_rest(char: str) -> bool:
    return char == "_" or char == "'" or char.isalnum() or "\u0300" <= char <= "\u036f"


class Lexer:
    """Preserve docs as tokens; discard only ordinary comments/whitespace."""

    def __init__(self, source: str):
        self.source = source
        self.size = len(source)

    def block_end(self, start: int) -> int:
        # Lean's whitespace scanner consumes the third character when it
        # distinguishes an ordinary comment from /-- and /-!. Doc openers
        # also consume three characters. Nested markers consume only two.
        # In particular, /-/-/ is an ordinary comment, not an unterminated
        # pair of nested comments (verified with Lean 4.33.1 parseHeader).
        depth, pos = 1, start + 3
        while pos < self.size:
            if self.source.startswith("/-", pos):
                depth += 1
                pos += 2
            elif self.source.startswith("-/", pos):
                depth -= 1
                pos += 2
                if not depth:
                    return pos
            else:
                pos += 1
        raise LexicalError("unterminated_comment", "Unterminated block comment.", start)

    def raw_end(self, start: int) -> int | None:
        if self.source[start] != "r":
            return None
        pos = start + 1
        while pos < self.size and self.source[pos] == "#":
            pos += 1
        if pos == self.size or self.source[pos] != '"':
            return None
        closing = '"' + "#" * (pos - start - 1)
        end = self.source.find(closing, pos + 1)
        if end < 0:
            raise LexicalError("unterminated_string", "Unterminated raw string literal.", start)
        return end + len(closing)

    def string_end(self, start: int, interpolated: bool = False) -> int:
        pos = start + 1
        while pos < self.size:
            char = self.source[pos]
            if char == "\\":
                pos += 2
            elif char == '"':
                return pos + 1
            elif interpolated and char == "{":
                pos = self.braced_end(pos)
            else:
                pos += 1
        raise LexicalError("unterminated_string", "Unterminated string literal.", start)

    def char_end(self, start: int) -> int | None:
        # An apostrophe in foo' is part of the identifier, not a character quote.
        pos = start + 1
        if pos >= self.size:
            return None
        if self.source[pos] == "\\":
            pos += 1
            if pos >= self.size:
                return None
            pos += {"x": 3, "u": 5}.get(self.source[pos], 1)
        else:
            pos += 1
        return pos + 1 if pos < self.size and self.source[pos] == "'" else None

    def ident_end(self, start: int) -> int:
        pos = start
        while True:
            if self.source[pos] == "«":
                end = self.source.find("»", pos + 1)
                if end < 0:
                    raise LexicalError("unterminated_identifier", "Unterminated escaped identifier.", pos)
                pos = end + 1
            else:
                pos += 1
                while pos < self.size and _id_rest(self.source[pos]):
                    pos += 1
            if pos < self.size and self.source[pos] == ".":
                # Keep qualified names whole, including a partial trailing dot.
                pos += 1
                if pos < self.size and _id_start(self.source[pos]):
                    continue
            return pos

    def braced_end(self, start: int) -> int:
        """Skip an interpolation expression, including nested quoted strings."""
        pos, depth = start + 1, 1
        while pos < self.size:
            char = self.source[pos]
            if self.source.startswith("/-", pos):
                pos = self.block_end(pos)
            elif self.source.startswith("--", pos):
                end = self.source.find("\n", pos + 2)
                pos = self.size if end < 0 else end + 1
            elif (end := self.raw_end(pos)) is not None:
                pos = end
            elif char == '"':
                # A nested interpolation has an immediately preceding '!'.
                previous = self.source[:pos].rstrip()
                pos = self.string_end(pos, previous.endswith("!"))
            elif char == "'" and (end := self.char_end(pos)) is not None:
                pos = end
            elif _id_start(char):
                pos = self.ident_end(pos)
            elif char == "{":
                depth += 1
                pos += 1
            elif char == "}":
                depth -= 1
                pos += 1
                if depth == 0:
                    return pos
            else:
                pos += 1
        raise LexicalError("unterminated_interpolation", "Unterminated string interpolation.", start)

    def tokens(self) -> list[Token]:
        result: list[Token] = []
        pos = 0
        while pos < self.size:
            char = self.source[pos]
            if char.isspace():
                pos += 1
                continue
            start = pos
            if self.source.startswith("--", pos):
                end = self.source.find("\n", pos + 2)
                pos = self.size if end < 0 else end + 1
                continue
            if self.source.startswith("/-", pos):
                is_doc = self.source.startswith(("/-!", "/--"), pos)
                pos = self.block_end(pos)
                if is_doc:
                    result.append(Token("doc", self.source[start:start + 3], start, pos))
                continue
            if (end := self.raw_end(pos)) is not None:
                pos, kind = end, "literal"
            elif char == '"':
                # Standard bang-prefixed interpolators and dbg_trace accept
                # nested expressions containing their own strings.
                interpolated = bool(result and result[-1].value in {"!", "dbg_trace"})
                pos, kind = self.string_end(pos, interpolated), "literal"
            elif char == "'" and (end := self.char_end(pos)) is not None:
                pos, kind = end, "literal"
            elif char == "`":
                pos += 1
                while pos < self.size and self.source[pos] == "`":
                    pos += 1
                if pos < self.size and _id_start(self.source[pos]):
                    pos = self.ident_end(pos)
                kind = "quoted_name"
            elif _id_start(char):
                pos, kind = self.ident_end(pos), "ident"
            else:
                pos, kind = pos + 1, "symbol"
            value = self.source[start:pos] if kind not in {"literal", "quoted_name"} else "<" + kind + ">"
            result.append(Token(kind, value, start, pos))
        return result


def _word(tokens: list[Token], pos: int, word: str) -> bool:
    return pos < len(tokens) and tokens[pos].kind == "ident" and tokens[pos].value == word


def _import(tokens: list[Token], start: int) -> tuple[int, int, list[str], str] | None:
    """Return next index, import-token index, qualifiers, and module name."""
    pos, qualifiers = start, []
    for qualifier in ("public", "meta"):
        if _word(tokens, pos, qualifier):
            qualifiers.append(qualifier)
            pos += 1
    if not _word(tokens, pos, "import"):
        return None
    import_pos = pos
    pos += 1
    if _word(tokens, pos, "all"):
        qualifiers.append("all")
        pos += 1
    if pos >= len(tokens) or tokens[pos].kind != "ident" or tokens[pos].value in {
        "import", "public", "meta", "module", "prelude"
    }:
        return pos, import_pos, qualifiers, ""
    return pos + 1, import_pos, qualifiers, tokens[pos].value


def check_source(source: str, path: str = "<memory>") -> dict[str, Any]:
    """Return JSON-safe evidence for this exact UTF-8 source; never modify it."""
    newlines = [-1] + [pos for pos, char in enumerate(source) if char == "\n"]

    def location(offset: int) -> dict[str, int]:
        line = bisect_right(newlines, offset - 1)
        return {"line": line, "column": offset - newlines[line - 1]}

    report: dict[str, Any] = {
        "schema_version": 1, "path": path,
        "sha256": hashlib.sha256(source.encode("utf-8")).hexdigest(),
        "ok": True, "scope": SCOPE, "header_end": None, "imports": [], "errors": [],
    }
    try:
        tokens = Lexer(source).tokens()
    except LexicalError as error:
        report["errors"].append({"code": error.code, **location(error.offset), "message": str(error)})
        report["ok"] = False
        return report

    pos = 0
    for prefix in ("module", "prelude"):
        if _word(tokens, pos, prefix):
            pos += 1
    while parsed := _import(tokens, pos):
        next_pos, import_pos, qualifiers, module = parsed
        report["imports"].append({**location(tokens[import_pos].start), "module": module,
                                  "qualifiers": qualifiers, "late": False})
        if not module:
            report["errors"].append({"code": "missing_module", **location(tokens[import_pos].start),
                                      "message": "Import is missing its module identifier."})
            pos = next_pos
            break
        pos = next_pos
    if pos < len(tokens):
        first = tokens[pos]
        reason = {"/-!": "module documentation", "/--": "declaration documentation"}.get(
            first.value, "non-header source token")
        report["header_end"] = {**location(first.start), "token": first.value, "reason": reason}

    # Parenthesized syntax quotations and literal/qualified names are not file
    # import commands. This is deliberately not an extensible Lean parser.
    delimiters: list[Token] = []
    matching = {")": "(", "]": "[", "}": "{"}
    while pos < len(tokens):
        token = tokens[pos]
        if token.kind == "symbol" and token.value in {"(", "[", "{"}:
            delimiters.append(token)
        elif token.kind == "symbol" and token.value in matching:
            if not delimiters or delimiters[-1].value != matching[token.value]:
                report["errors"].append({"code": "unmatched_delimiter", **location(token.start),
                                          "message": "Cannot reliably scan an unmatched closing delimiter."})
            else:
                delimiters.pop()
        elif not delimiters and _word(tokens, pos, "import"):
            parsed = _import(tokens, pos)
            assert parsed is not None
            _, _, _, module = parsed
            report["imports"].append({**location(token.start), "module": module, "qualifiers": [], "late": True})
            boundary = report["header_end"]
            report["errors"].append({"code": "late_import", **location(token.start),
                "message": f"Import follows {boundary['reason']} at {boundary['line']}:{boundary['column']}; move all imports before it.",
                "header_ended_at": boundary})
        pos += 1
    if delimiters:
        report["errors"].append({"code": "unclosed_delimiter", **location(delimiters[0].start),
                                  "message": "Cannot reliably scan an unclosed delimiter."})
    report["ok"] = not report["errors"]
    return report


def check_file(path: str | Path) -> dict[str, Any]:
    path = Path(path)
    # read_bytes preserves CRLF, so the reported hash covers the actual file.
    return check_source(path.read_bytes().decode("utf-8"), str(path))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="+", help="Lean source files to check")
    parser.add_argument("--json", action="store_true", help="Print a JSON report array")
    args = parser.parse_args(argv)
    reports, read_error = [], False
    for path in args.paths:
        try:
            report = check_file(path)
        except (OSError, UnicodeError) as error:
            read_error = True
            report = {"path": path, "ok": False, "scope": SCOPE,
                      "errors": [{"code": "read_error", "message": str(error)}]}
        reports.append(report)
    if args.json:
        print(json.dumps(reports, ensure_ascii=False, indent=2))
    else:
        for report in reports:
            if report["ok"]:
                print(f"{report['path']}: import-header order OK ({len(report['imports'])} imports)")
            for error in report["errors"]:
                print(f"{report['path']}:{error.get('line', 0)}:{error.get('column', 0)}: "
                      f"{error['code']}: {error['message']}")
        print(SCOPE)
    return 2 if read_error else int(any(not report["ok"] for report in reports))


if __name__ == "__main__":
    raise SystemExit(main())
