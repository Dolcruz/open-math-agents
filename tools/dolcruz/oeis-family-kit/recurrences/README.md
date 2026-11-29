# Finite transfer and language certificates

This package implements the reusable mathematical architecture observed in
jleguina's accepted OEIS proofs: identify a finite state space, prove its
relationship to the counted objects, check one exact finite certificate, and
transport that certificate to all lengths. It is newly written code. It does
not copy a contributor's private generator, and it is not an OEIS submission.

`TransferCertificate.lean` proves that an integer vector identity

```
T^r v = c[0] v + c[1] T v + ... + c[r-1] T^(r-1) v
```

implies the same recurrence after every further application of `T` and after
every linear output weighting. It also proves two independent enumeration
bridges: a sum over all weighted state trajectories, and the cardinality of all
words accepted by a deterministic finite automaton. The language count is
defined directly by filtering the finite set of all words, not by defining it
to be the desired recurrence.

`generate_transfer.py` takes either an integer matrix, initial vector and output
vector, or a deterministic transition table, Boolean accepting states and start
state. Exact integer linear algebra proposes a vector certificate. The emitted
Lean file checks the finite vector equality with ordinary kernel `decide` and
then applies the proved all-length theorem. For DFA inputs it also checks the
matrix/table agreement and terminal-vector agreement in Lean. A supplied
`coefficients` list can request a particular recurrence; it is rejected if the
full vector identity fails. `expected_coefficients` checks the discovered order
and coefficients against a planning expectation.

No scalar prefix fitting is used. The external SymPy computation is an
untrusted proposal. The finite identity and its propagation are Lean proofs.

## Usage

The Python dependency is SymPy. Example generation:

```bash
python3 generate_transfer.py NoConsecutiveOnes.json --out NoConsecutiveOnes.lean
python3 generate_transfer.py NoThreeOnes.json --out NoThreeOnes.lean
```

The examples have three and four states, including an absorbing rejecting
state. Their certified language counts satisfy order-two and order-three
recurrences with coefficients all equal to one. The formal claims concern the
explicit DFA languages. Adapting them to a separately stated forbidden-pattern
definition requires the corresponding equivalence proof.

`verify_transfer.py` runs a supplied Lean command without a shell, checks that
the generated source still has its recorded SHA256, saves the complete log, and
requires the final theorem axiom reports to use only `propext`,
`Classical.choice`, and `Quot.sound`.

The supplied Lean command must use the intended project's pinned toolchain and
dependencies. For example, from a configured Lake project:

```bash
LEAN_COMMAND=(lake env lean)
python3 verify_transfer.py /path/to/NoConsecutiveOnes.lean -- "${LEAN_COMMAND[@]}"
```

When multiple workers share one memory-limited machine, an optional lock can
serialize compilation:

```bash
python3 verify_transfer.py /path/to/NoConsecutiveOnes.lean -- \
  flock /path/to/shared-lean.lock lake env lean
```

The certificate JSON distinguishes generation from successful checking.
Metadata, input, template and emitted Lean hashes permit exact reconstruction.
Canonical contest checking and fresh eligibility review are separate steps.

## Validation and limitations

The initial validation used Lean 4.33.1 and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`. The entire generic core, including the DFA/cardinality bridge and
`language_recurrence`, passed Lean 4.33.1 using narrow cached Mathlib imports in
6.517 seconds under the shared lock. Both generated DFA instances passed before
the subsequent addition of axiom-report commands: 9.919 seconds for the
order-two instance and 4.776 seconds for order three. Their mathematical source
is unchanged, but the current exact files and the new verification wrapper have
not been recompiled together. The current JSON therefore does not mark them
verified. The generator rejected an incorrect supplied coefficient vector, an
out-of-range DFA target, a ragged matrix, and non-Boolean acceptance entries.

A deliberately altered Lean certificate check was killed for resource pressure;
that event is not counted as an invalid-certificate rejection test. Optional
testing was stopped. This is an explicit validation limit, not evidence about
the kernel's handling of that altered artifact.

The engine establishes a theorem about the supplied transfer system or DFA.
An OEIS solution still needs a faithful formal statement, a proved bridge from
its original objects to these states, all requested initial values and other
claims, a literature/duplicate check, and canonical verification. No new OEIS
solve or points are claimed by this package.

## Provenance

Method evidence: jleguina's accepted
[A210100 PR74284](https://github.com/lefttosolve2/open-math-agents/pull/74284),
[A204624 PR73125](https://github.com/lefttosolve2/open-math-agents/pull/73125),
[A208044 PR72913](https://github.com/lefttosolve2/open-math-agents/pull/72913),
[A210101 PR72536](https://github.com/lefttosolve2/open-math-agents/pull/72536), and
[A198638 PR65459](https://github.com/lefttosolve2/open-math-agents/pull/65459).
Their row/label transfer proofs motivated this
generic engine; their Lean code is not included in this package.
