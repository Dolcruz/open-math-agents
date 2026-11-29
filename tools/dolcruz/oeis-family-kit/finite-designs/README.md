# Finite balanced-team certificates

`BalancedTournament.lean` defines schedules independently of any desired
existence theorem. A schedule has `2*n+1` rounds and players, one resting player
per round, two teams of size `n`, and the prescribed same-team and opposite-team
counts for every pair. It contains a complete kernel proof of the nine-player
rook-grid construction.

`generate_balanced_certificate.py` accepts any odd square matrix of labels
`0,1,2`. It validates all row and pair counts and emits a standalone Lean
certificate. The emitted theorem uses ordinary kernel `decide`; the Python
validation is not trusted by Lean. An example is `rook9.json`, with generated
output `Rook9Generated.lean`.

```bash
python3 generate_balanced_certificate.py rook9.json Rook9Generated.lean
lake env lean Rook9Generated.lean
```

The example has nine rounds, four players per team and 36 unordered player
pairs. Every pair plays together three times and against each other four times.
The formula-defined and generated certificates both passed Lean 4.33.1; the
axiom audit reported only `propext`, `Classical.choice` and `Quot.sound`.

This is a reusable certificate example, not a new open-problem submission.
The conjecture in [OEIS A274332](https://oeis.org/A274332) would exclude nine
players because nine is not prime. However, Finizio and Mosconi already gave
balanced whist designs on nine players in 2010. Their Definition 2.4, together
with the round definitions, provides exactly the required two-line schedule:
each line forms one four-player team. The candidate was therefore excluded by
the prior-work gate.

Primary reference: N. J. Finizio and S. J. N. Mosconi, *Balanced Whist Tournaments*,
JCMCC 73 (2010), 143–158,
[publisher PDF](https://combinatorialpress.com/article/jcmcc/Volume%20073/vol-073-paper%2012.pdf).
The explicit rook-grid certificate and its Lean implementation here were
constructed independently; no mathematical priority over the prior literature
is claimed.

For a future target, the original source's scheduling conditions must be checked
against these definitions. A certificate for weaker conditions does not solve
that target. Fresh repository, literature and competing-PR checks remain required.
