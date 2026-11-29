# Source polarity in family-scan results

The scanner now inspects bounded proof sources before ranking and applying
`--limit`. Each ancestor/sibling pointer carries `polarity`, `polarity_status`,
`polarity_reason`, and `reuse_role`. Existing pointer names remain compatible;
`nearest_proved_ancestor` means a source file was present, not that its conclusion
was positive. Read its polarity fields before planning an adapter.

A recognized `OMA.solution` is a positive source that still requires a
mathematical bridge to the exact child hypothesis. It does not show that a
stronger reduction hypothesis follows. A recognized `OMA.disproof` is retained
for manual inspection, including useful counterexample or contradiction
lemmas. A refuted ancestor makes the candidate `refuted_ancestor_manual_only`,
even when positive sibling sources exist. This does not establish that every
child is false. The scanner never authorizes publication.

Comment/string declarations are ignored, including nested comments and raw
strings. The conservative command index follows namespaces and section/mutual
scopes, recognizes root-qualified conclusion names, and leaves duplicate,
missing, or ambiguous conclusions unclassified. It is not a Lean parser or a
replacement for the canonical checker.

The existing per-file and total byte limits still apply. Ancestor sources are
inspected first, with smaller sources first, and shared blobs are read once.
Skipped or unread sources are explicitly unclassified and never presumed
positive. Consequently a large file such as the A105720 root stays unclassified
under the default 65,536-byte per-file limit; raise that limit intentionally to
inspect it. The total budget now covers candidate sources before result
truncation. Only evidence referenced by returned results is printed.

Run the focused regression suite from this directory:

```bash
python -m unittest -v test_family_scan_polarity.py
```

The suite uses local temporary Git repositories and requires no network or Lean.
It tests the actual declarations from A108569, A105720, and A060957, scope and
comment/string handling, ambiguity, ranking before `--limit`, explicit budget
fallbacks, source deduplication, and existing exact-proof exclusion.
