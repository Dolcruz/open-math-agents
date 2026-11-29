# Lean import-header preflight

`header_guard.py` catches imports placed after Lean has left the file's import
header. It runs with Python 3.10 or newer and the standard library. It does not
need Lean, Mathlib, a dependency cache, network access, or repository access.

This guard checks source layout. Passing it does not establish that a proof
compiles, that an imported module exists, or that its theorem and axioms are
valid. Continue to run the repository linter and canonical Lean checker.

## Use

Run it against the exact proof files before publishing a branch or opening a PR:

```sh
python tools/dolcruz/header_guard.py proofs/Example.R1.H1.lean
python tools/dolcruz/header_guard.py --json proofs/Example.R1.H1.lean proofs/Other.R1.H2.lean
```

It reports every late import and the first source token that ended the header.
For example, an attribution written as `/-! ... -/` between the canonical
reduction import and the reused source's Mathlib imports is rejected. Put the
module documentation after all imports, or use an ordinary `/- ... -/` comment
for attribution that must precede imports.

The exit status is 0 when all files pass this guard, 1 for a detected ordering
or lexical problem, and 2 when any input cannot be read as UTF-8. Batch checks
inspect every requested file. Source files are never modified.

`--json` returns an array containing the file's SHA256, discovered imports,
header boundary, and diagnostics with one-based line/column positions. The
hash covers the original UTF-8 bytes, including CRLF line endings. Each report
also carries the limited validation scope. The callable API is
`check_source(source, path="<memory>")` or `check_file(path)`; both return the same
JSON-safe report structure.

## What it recognizes

The header may start with `module` and then `prelude`. It recognizes import
directives with `public`, `meta`, and `all` in their Lean 4.33.1 positions, and
qualified or escaped module names. Header-layout recognition does not validate
the semantic restrictions on those modifiers.

Ordinary block comments, including nested comments, and `--` line comments are
whitespace. Both `/-!` module documentation and `/--` declaration documentation
are source tokens and end the header. A documentation-looking marker nested
inside an ordinary comment remains part of that ordinary comment.

The scan excludes import words inside ordinary, raw, and standard
bang-prefixed interpolated strings; character literals; escaped or qualified
names; quoted names; and balanced syntax-quotation groups. Escaped quotes and
raw-string hash delimiters are handled. Unterminated comments, strings, or
escaped identifiers and unbalanced ordinary delimiters cause a failed scan
rather than silently hiding the remainder of the source.

This is a lexical guard, not an extensible Lean parser. It does not interpret
custom syntax, macros, or antiquotations. The body scan skips balanced
parenthesis, bracket, and brace groups when looking for file-level import
commands. Syntax or elaboration issues outside this narrow scope remain the
canonical checker's responsibility.

## Regression evidence

The focused test suite contains 37 tests, including nested documentation
markers inside ordinary comments, quotes inside comments, comment delimiters
inside strings, raw and interpolated strings, quoted import syntax, primed
identifiers, escaped names, CRLF locations, CLI exit status, and unchanged input
bytes. It also covers Lean's compact `/-/-/` ordinary-comment case; that behavior
was checked using Lean 4.33.1's `parseHeader`.

```sh
python -m unittest discover -s tools/dolcruz -p test_header_guard.py
```

The complete eight-file regression corpus contains 2,290,263 bytes. Both
original failing proofs are rejected; both repairs and all four additional
proofs pass. Every reported header boundary was compared with Lean 4.33.1's
`parseHeader` without loading the proofs' dependencies or elaborating them.

| Source case | Exact Git blob | Result |
|---|---|---|
| Original Erdos643 stability H1 | `e2993cf081835f1d5380baf0bf0bc3e5fc379303` | Rejects import at line 14 |
| Original Kaplansky H2 | `ce6278055f018471bb32a97d0739bde5cadede34` | Rejects 54 imports at lines 13–66 |
| Repaired Erdos643 stability H1 | `afcdbc9f26f0e7cb12093291036b8c3ea33219b6` | Pass |
| Repaired Kaplansky H2 | `03ab0bd3ae4ba63a44719ad0fdacff64cc414bcb` | Pass |
| A023887 R1.H2.R1.H1 | `5b1d10ad805840714c304ab9405d29569669592b` | Pass |
| Erdos694 inf_unique R1.H1 | `45ab97de5dd7849a6554dcc79750ed77aae82bb9` | Pass |
| Erdos131 pham_zakharov R1.H1 | `2ecbe654f925e1478d0db9de6bf6b3a411b1dabd` | Pass |
| Prepared Erdos100 guth_katz R1.H1.R1.H2 | `ca10cbab032171ce5d354d14c781f15509117f35` | Pass |

The guard follows the versioned primary source for
[Lean's header grammar](https://github.com/leanprover/lean4/blob/v4.33.1/src/Lean/Parser/Module/Syntax.lean),
[comment and literal scanning](https://github.com/leanprover/lean4/blob/v4.33.1/src/Lean/Parser/Basic.lean),
and [header parsing](https://github.com/leanprover/lean4/blob/v4.33.1/src/Lean/Parser/Module.lean).
