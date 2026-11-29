# A382518 certificate work archive

This is an isolated archive branch, not an upstream PR base. Its tree intentionally
contains only work artifacts; it does not preserve the upstream repository tree.
Restore these files into a fresh, verified current checkout before preparing any PR.

The target is the second conjecture in https://oeis.org/A382518: lengths assigned
to greedy bin 3 connect opposite chessboard colors. Squared lattice lengths are
processed in increasing order. Obstructions are nondegenerate integer lattice
triangles with three distinct squared lengths. This distinctness convention is
forced by the published initial values, which put squared lengths 1 and 2 in the
same bin. The independent enumeration agrees with all 50 published terms.

The proposed complete proof uses two side-six squares with lower-left corners
(2,3) and (3,2). Their vertex squared norms are 13,73,85,145, all in bin 3; side
squared lengths 36 have bin 1 and diagonal squared lengths 72 have bin 2.
A finite two-color obstruction excludes bin 3 at every even squared norm outside
the prefix through 882. The geometry, exact greedy definitions, and final
induction are being preserved separately by root; LatticeGadget is an external
dependency of these archived modules.

## Exact validation status at the environment interruption

- LatticeCertificate.lean: compiled successfully in Lean 4.33.1. Its generic
  checker soundness uses only propext, Classical.choice, and Quot.sound.
- LatticePrefixData.lean: compiled successfully. No theorem claims are encoded
  in the packed data; all data is subsequently checked.
- The late row n=881 and all rows n<50 passed decide +kernel.
- LatticePrefix.lean's complete 883-row check was running when the environment
  disconnected. No completion was received. It is NOT recorded as verified.
- LatticeCertificateAgreement.lean and LatticePrefixFacts.lean contain complete
  proof text, but remain uncompiled because the runtime became unavailable.
- Independent JavaScript reconstruction and verification checked all 883 rows:
  695 actual triangle witnesses, 237590 Heron acceptance pairs, and 14221 norm
  tests. This is evidence about the certificate, not a substitute for Lean.
- A separate exact-integer scan found no even bin-3 length through 1,000,000.
  No claim of a completed accepted proof, publication, or awarded points is made.

The finite verifier checks positive norm membership, verifies that the chosen
color has no smaller same-color pair passing the necessary Heron square test,
and checks actual integer-coordinate triangles blocking every earlier color.
The generic soundness theorem turns these conditions into exact greedy-row facts.

Packing stores each color and witness offset in a 14-bit record (4+10 bits).
Each witness uses four signed coordinates offset by 32, occupying 24 bits.
There are 883 rows and 990 witness records, including unused zero-bin slots.
Modulo 1000000007, the packed row code is 452349790 and the witness code is 361193575.

Run python generate_certificate.py in a disposable directory to reproduce the
packed Lean module and independent audit. The standalone generator is preserved
from context after the outage and has not itself been executed in Python in that
form; its equivalent Python components and independent JavaScript reconstruction
were executed successfully. It requires only the standard library.

Resume by compiling the data and generic verifier, then check the remaining
prefix. Prefer chunks of about 50 rows if one large kernel reduction causes
memory pressure. Compile the agreement and prefix facts, combine with root's
geometric induction, inspect axiom output, recheck current root/PR eligibility,
and only then mark an intake entry proof_ready. Never submit this archive branch
as an upstream PR base.

The first conjecture's phrase about axial and diagonal edges is ambiguous.
The numerical fact at n=61 is bin 1 with direction (5,6), but the parity proof
does not rely on interpreting or strengthening that first conjecture.
