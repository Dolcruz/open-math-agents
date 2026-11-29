namespace A186564Vertical

/-- Extract the first three entries of each base 81 column. -/
def top (k x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (x / 81 ^ i % 27) * 27 ^ i

/-- Extract the last three entries of each base 81 column. -/
def bottom (k x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (x / 81 ^ i / 3 % 27) * 27 ^ i

end A186564Vertical
