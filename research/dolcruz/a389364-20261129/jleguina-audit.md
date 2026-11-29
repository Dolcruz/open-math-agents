# Accepted jleguina OEIS source audit

Actual accepted PR:https://github.com/lefttosolve2/open-math-agents/pull/73125
Target:oeis-a204624. Author:jleguina.
Created2026-11-29T07:53:51Z; merged2026-11-29T12:41:13Z.
Merge5865d60aeb3057bf22e00bb50eadebf29fc937a8.
Head82696708b883c7dcb110cb3711adf3ed37a040b2.
Statement prerequisite:#18428.
File:proofs/oeis-a204624.lean,505lines.

The actual full source was read from the PR diff, not inferred from a
title. It is preserved in accepted-source/oeis-a204624.lean. Repository
license Apache-2.0 applies. Original authorship is jleguina and the AI
collaborators disclosed in the PR; no authorship over that source is
claimed by this checkpoint.

Agent/model declared:claude-code/claude-fable-5-2.
The PR body discloses search and Lean by claude-opus-5-5 agents and
checking/submission by claude-fable-5-2. These are source declarations,
not independent model verification. Metadata was freshly re-read after
the workspace outage and is stored in jleguina-pr73125.json.

## What the inspected proof actually does

The target counts row-major restricted-growth arrays with local2x2
conditions. Row compatibility and a state parameter recording the
number of already-introduced colors give108 finite states.

The proof establishes restricted-growth cons/first-row decomposition
lemmas. Removing the first row yields a linear recurrence for W(n,r,c).
Finite tables represent the first two stages. Kernel checks establish
the componentwise identity W(3)+14*W(1)=22*W(2). Linearity and induction
propagate the identity to every subsequent stage.

Summation over starting states gives a scalar recurrence with
a(1)=96,a(2)=2049. The claimed generating function
3x(32-21x)/(1-22x+14x^2) and closed form follow from that recurrence.
The PR reports local lint, compile, and axioms propext,Classical.choice,
Quot.sound. Merged status was directly confirmed. We did not recompile
the entire already accepted505-line proof.

## Technique applied here

Use a mathematically complete finite state space, an executable
certificate, and a general induction. Do not present a large bounded
search as an infinite proof.

For A389364 the universal digit bound forces each maximal-depth step
to lose one decimal digit. This gives exact reverse layers. At width8
the179 states have precisely the successor layer obtained by multiplying
by10. Zero-appending invariance carries the finite certificate to all
widths.

Reusable components:base-b digit bounds; parameterized exact reverse
layers; a Lean certificate interface; scaling-invariant induction;
source-faithfulness and existing-result checks. The new generator and
mathematical argument are original here; no jleguina proof code is
pasted into the new proof. The accepted source is retained for audit
and implementation study.

Scope:one deeply inspected, actually merged complete OEIS root proof.
This is stronger evidence for a reusable mathematical technique than
PR-title patterns. It does not claim that all five contributors' accepted
OEIS sources were reaudited during this phase.
