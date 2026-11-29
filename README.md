# Verified complete OEIS A179831 proof

This branch is a recovery and validation archive. It is not a pull-request branch; its tree intentionally contains only these artifacts.

The proof establishes the complete registered conjecture: entry 164 is zero, there are exactly 119 zeroes among entries 1 through 164, and every entry after 164 is one.

Proof: proofs/oeis-a179831.lean
SHA256: 04955b1c0810b6728dba50395f382eaac178d546c7b106447b8b9d4672e77c01
Git blob: 1de8660dbdb22fadf2f9fd26755df7a583348968

Statement: statements/oeis-a179831.lean
SHA256: 2fe1d722e492f9f30da2dfb4614ca0f77c6bebe2c198cb6d43d506e859f30e38
Git blob: 944530d65e94a12403155e66001d1e1d6bd68028
The clean statement submission branch is codex/lts-a179831-statement-20261129 at commit51228eae733752192531873ea19a8d8504e9885f.

Validation used official Lean4.33.1. Eleven local modules containing the exact mathematical declarations passed the kernel, including all22 transition certificates, all21 prefix blocks and the complete final theorem. The final theorem depends only on propext, Classical.choice and Quot.sound. A second final check confirmed production's scoped resource options. The proof passes the repository static checker.

The checked statement snapshot and the final statement have identical noncomment Lean declarations. The production mathematical bodies match the checked module assembly; production removes local imports and diagnostics and scopes resource options. See validation manifests. Full canonical single-file compilation remains for official CI. The local single-file attempt exceeded its3GB process budget, while module verification peaked at2469340KiB.

The proof must remain held until this exact statement is merged upstream. Before submission, verify current main's statement blob, complete exact-target rival search, existing proof absence, reduction closure and the immutable proof identity. Do not submit this archive branch. Create a fresh upstream-based branch containing only the proof when eligible.

Source: https://oeis.org/A179831
Definition chain: A179831(n)=A179830(4*n+1), with A179830 selecting the first central column of A179757. The stale inherited title is inconsistent with the formula; the statement explains the selected bit.
Statement encoding attribution: Sudharsan Rajendiran, merged PR82814.
Universal tree-map core attribution: DanielZagaynov, open/unmerged PR86804. No claim that this source proof was accepted.
The new seed56 invariant, source fidelity audit, bounded certificate generation and exact-target adapter are documented with the artifacts.
Parameterized generator and original source-data audit: https://github.com/Dolcruz/open-math-agents/tree/4914d969e5858f94e8f82fbd813f17b9c1ab7a35/tools/dolcruz/tree-family

No new points or accepted upstream proof are claimed by this archive.
