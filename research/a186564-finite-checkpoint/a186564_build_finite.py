"""Generate kernel certificates from independently enumerated local data.

C++/JS TSV source codes have little-endian columns. Lean qok/enum use
high-first columns so extension is 27 * prefix + new_column. The explicit
reverse3 conversion below is mandatory. Digits inside each column stay
little-endian in both representations.
"""
from pathlib import Path
HERE = Path(__file__).resolve().parent

def reverse3(s):
    return (s % 27) * 729 + ((s // 27) % 27) * 27 + s // 729

def lookup_tree(xs):
    if not xs: return "[]"
    if len(xs) == 1:
        s, ds = xs[0]
        return f"if s = {s} then {ds} else []"
    k = len(xs) // 2
    return (f"if s < {xs[k][0]} then (" + lookup_tree(xs[:k]) +
            ") else (" + lookup_tree(xs[k:]) + ")")

def dispatch(lo, hi, indent=2):
    pad = " " * indent
    if hi - lo == 1:
        b = 32 * lo
        return (f"{pad}have hh := qok_chunk{lo} ⟨s - {b}, by omega⟩ ⟨d, hd⟩\n"
                f"{pad}change qok ({b} + (s - {b})) d = (rawNext ({b} + (s - {b}))).contains d at hh\n"
                f"{pad}have he : {b} + (s - {b}) = s := by omega\n"
                f"{pad}simpa only [he] using hh\n")
    mid = (lo + hi) // 2
    return (f"{pad}by_cases h{mid} : s < {32 * mid}\n" +
            f"{pad}·\n" + dispatch(lo, mid, indent + 2) +
            f"{pad}·\n" + dispatch(mid, hi, indent + 2))

def main():
    entries = {}
    for line in (HERE / "a186564_quads.tsv").read_text().splitlines():
        s, d = map(int, line.split())
        entries.setdefault(reverse3(s), []).append(d)
    entries = sorted(entries.items())
    assert sum(len(ds) for _, ds in entries) == 721
    s = (HERE / "A186564FiniteBase.txt").read_text()
    s += "def rawNext (s : ℕ) : List ℕ :=\n  " + lookup_tree(entries) + "\n\n"
    s += "def nextCols (s : ℕ) : List ℕ := (rawNext s).dedup.filter (fun d => d < 27)\n\n"
    s += (HERE / "A186564EnumerationDefs.txt").read_text()
    for k in range(616):
        size = min(32, 19683 - 32 * k)
        s += (f"theorem qok_chunk{k} : ∀ s : Fin {size}, ∀ d : Fin 27, "
              f"qok ({32*k}+s.val) d.val = (rawNext ({32*k}+s.val)).contains d.val := by decide +kernel\n")
    s += "\ntheorem qok_next (s d : ℕ) (hs : s < 19683) (hd : d < 27) : qok s d = (rawNext s).contains d := by\n"
    s += dispatch(0, 616)
    s += (HERE / "A186564FiniteTail.txt").read_text()
    s += "\nend A186564Finite\n"
    path = HERE / "A186564Finite.lean"
    path.write_text(s)
    print(f"wrote {path}: {len(s)} characters")

if __name__ == "__main__": main()
