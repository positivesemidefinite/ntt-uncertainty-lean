# PrimeGaps186 source attribution

The fragment-law, harmonic prime-sum and divisor-square proofs in `PrimeGap176/Upstream/` are adapted from OpenAI’s Apache-2.0 PrimeGaps186 development, pinned at commit `61340d0b74163003b32756bb16e91d9209a5e330`. The adaptation ports the selected declarations to Lean and Mathlib v4.32.1. The accompanying license is `LICENSE-Apache-2.0.txt`. [Pinned source](https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean)

`PrimeGap176/PhysicalSplit.lean` adapts `TrialPoissonSplit180.lean`, copyright 2026 Sahibzada Allahyar and Theodoros Yianni, licensed under Apache 2.0. It expresses the independent split and the integral over finitely many marks using the measure of the 176 trial. [Source release](https://doi.org/10.5281/zenodo.24430219)

`PrimeGap176/ProfileDomain.lean` adapts the proof of the support of the arithmetic prime configurations from the pinned PrimeGaps186 file.

`PrimeGap176/Upstream/DoubleMarginal.lean` ports the two-insertion squarefree harmonic-sum lemmas from lines 184096–184714 of the pinned PrimeGaps186 file.

`PrimeGap176/Upstream/OrdinaryPrimeInterval.lean` ports the finite prime-interval discrepancy estimate and its supporting declarations from the same PrimeGaps186 source. The estimate converts maximal von Mangoldt progression discrepancies to unweighted prime counts.

`PrimeGap176/Upstream/OrdinaryConductorSplit.lean` and `PrimeGap176/Upstream/OrdinaryConductorAssembly.lean` port the decomposition into primitive-character conductors and the conversion of the two conductor estimates into the all-moduli logarithmic saving. The assembly exposes the small- and large-conductor estimates as hypotheses.

The modules `PrimitiveCharacterIntervals`, `PrimitiveLargeSieve`, `OrdinaryConductorCommon` and the `Vaughan` modules in `PrimeGap176/Upstream/` port the corresponding Pólya–Vinogradov, multiplicative large-sieve, reciprocal-totient, Perron and Vaughan mean-value arguments from the same PrimeGaps186 source.

The `Dirichlet` modules in `PrimeGap176/Upstream/` port the parts of the same source needed for the small-conductor estimate and its specialization to the ordinary prime number theorem. The `PrimeBilinear` modules port the arithmetic comparison and its 39-coordinate specialization from PrimeGap182 commit `b77bf175bdedc5123027b3fcf0abc38427975770`. Deleting the marked coordinate gives the 38 variables used here. The present specialization uses the 176 frozen trial, window and presieve.

The finite-field files in `PrimeGap176/Upstream/TypeIII/` port prime-gap 182's CRT Fourier factorization, interval completion and elementary matrix estimates. Its source is credited to GPT-6 Astra (OpenAI), prompted by Romyar Sharifi. The interval weight calculations, rank-two Fourier reduction and subpower estimates also use the pinned Apache-2.0 PrimeGaps186 source. The 176 integer adapter and matrix estimate retain the original product kernel and replace the repeated-residue estimate by a pointwise bound and an integer gcd average. [Pinned 182 source](https://github.com/romyar1/prime-gaps-lean/tree/b77bf175bdedc5123027b3fcf0abc38427975770/formal)

The original file carries the following credits.

This file includes adapted declarations and local proof fragments from the projects below.
Their credits and Apache 2.0 notices apply to portions derived from those projects. They do not
assert authorship or a license for independently developed material or for this entire file.
Some reuse is limited to subarguments within otherwise independent proofs.

Modified: namespaces and imports consolidated; declarations renamed and reorganized; helpers
inlined; statements, definitions and proofs refactored for this development and its Mathlib API.
The adaptations are not asserted to be verbatim copies of the upstream files.

Attribution: FormalPantheon (frenzymath) contributors.
Adapted areas include the Stepanov and Weil finite-field arguments, Dirichlet L-functions,
large-sieve and Bombieri-Vinogradov estimates, and selected Maynard/Selberg arithmetic,
congruence-counting and tail arguments. These credits include local fragments of the
root-multiplicity, fiber-count, Euler-product, discrepancy and Selberg-moment proofs; they do
not assert that every declaration in these areas is derived from upstream.
Pinned source tree:
https://github.com/frenzymath/FormalPantheon/tree/ffbb65c21afc8a36ace67720f1b0df1c63d26bd1
Released upstream under the Apache License, Version 2.0:
https://github.com/frenzymath/FormalPantheon/blob/ffbb65c21afc8a36ace67720f1b0df1c63d26bd1/LICENSE

Attribution: PrimeNumberTheoremAnd (PNT+) contributors.
Authors of adapted upstream proof ranges include ajirving, giuseppe.sorge and teorth.
Adapted portions of the Mertens development run from `mangoldtLogError` through
`prime_correction_summable`; intervening arguments may be new or substantially rewritten.
Pinned source tree:
https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/47fa48680663df41146704d02a5b092d792bd5b9
Released upstream under the Apache License, Version 2.0:
https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/47fa48680663df41146704d02a5b092d792bd5b9/LICENSE

Copyright (c) 2026 Axiom Math. All rights reserved.
Authors: Axiom Math
Adapted portions of PrimeGapsLib occur in `PrimeGap186.finMulAntidiag_filter_coordinate`,
`PrimeGap186.zeta_pow_eq_card_finMulAntidiag`, `PrimeGap186.one_le_zeta_pow` and
`PrimeGap186.product_lcm_fiber_card_le`. The adaptations rename and move the declarations,
expand divisor-function notation, refactor finite-product arguments, and generalize the
product-fiber estimate to independent divisor supports.
Pinned source tree:
https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477
Released under Apache 2.0 license as described in the upstream LICENSE:
https://github.com/AxiomMath/PrimeGapsLib/blob/1faa7b14e82ddebc2772dfb9153922f01b106477/LICENSE
