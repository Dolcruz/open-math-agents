# Reviewed discriminant drafts: archived, not submitted

The seed-1 A260481 and seed-5 A260844 drafts are retained as reviewed mathematical work, with automatic publication disabled. These catalogue entries are presented as open conjectures, but external prior work supplies the needed degree theorem. We chose to leave this family and spend effort on eligible formalization steps. No new theorem priority or points are claimed.

C. J. Smyth, On the measure of totally real algebraic integers, J. Austral. Math. Soc.30 (1980),137–149, DOI https://doi.org/10.1017/S1446788700016426. Equation1.1 defines H(x)=x−x⁻¹; Lemma4, printed p139, gives degree2^n for inverse iterates starting at any odd integer. Positive inverse roots give exactly the OEIS recurrence. The fields are nested and each successive extension has degree2. The field discriminant tower formula therefore gives the requested square divisibility. This last assertion is a mathematical corollary; Smyth does not state the discriminant assertion verbatim.

The project also has an accepted all-odd-seed proof in proofs/oeis-a260457.lean, PR52738, merge58ae5c3526f56976fe813177afbc1a0d271dd5a4. Existing project work is reusable and is not by itself solved-elsewhere evidence: tools/oma.sh explicitly excludes this project's repository and its forks from that reporting mechanism. The decision for these OEIS roots rests on external literature and their open-conjecture classification.

The drafts instead adapt Raimo33's accepted seed-4 proof, PR36544, merge4cc8eff7cc3614ac5e7a26a97b65f9ecfe7bdfb9. Original attribution is retained. Seed1 starts with Gaussian norm5 and seed5 with29; both are2 modulo3. Structural radicands retain +4. The seed-1 map_one correction and seed-5 iterator bridge were independently reviewed.

Validation: repository static lint and exact source review passed. Full kernel verification is incomplete. Local attempts stopped on missing Mathlib dependencies and memory exhaustion; this is not a successful axiom audit. A260844's exact pending statement is PR97803, blob2d2e0a18b2c1066ebf818af387b8c76115c203fa. No proof may be released merely because that statement merges.

The desk returned HTTP403 during the attempt to obtain the relevant reporting lease. Consequently no solved-elsewhere report was stored by the site. This archive preserves the evidence for later reporting through an available authorized desk session. It is not an external review-report issue.
