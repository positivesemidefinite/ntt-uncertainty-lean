# Notice

Copyright 2026 Sahibzada Allahyar and Theodoros Yianni.

The code and data in `lean/` and `checks/` are licensed under the Apache License 2.0 (`LICENSE-CODE`). The paper in `paper/` is licensed under CC BY 4.0 (`LICENSE-PAPER`).

## Upstream Lean development

The Lean proof builds on, and in places adapts, the public project `romyar1/prime-gaps-lean` at revision `b77bf175bdedc5123027b3fcf0abc38427975770` (<https://github.com/romyar1/prime-gaps-lean>). That project's attribution is: **GPT-6 Astra (OpenAI), prompted by Romyar Sharifi.** The build described in `lean/README.md` compiles a checkout of that revision; its files are not redistributed here.

According to that project's own notice:

- it vendors OpenAI's public `PrimeGaps186` development, under the Apache License 2.0;
- its source headers retain attribution for adapted material from FormalPantheon, PrimeNumberTheoremAnd and Axiom Math's PrimeGapsLib, under the Apache License 2.0.

Mathlib and the other pinned Lean dependencies are under their own licenses and are not redistributed here.

## Files that carry adaptation headers

The following files in `lean/proof/` state in their headers that they adapt material from `romyar1/prime-gaps-lean` at `b77bf175…`, from OpenAI's PrimeGaps186, or from both:

| File | Header states |
|---|---|
| `TrialCentralCuts180.lean` | Adapted from `HarmanSmallBoxes182`, `HarmanBoundaryArithmetic182` and `HarmanSmallBoolean182` (`b77bf175…`), and from the Apache-2.0 OpenAI PrimeGaps186 proof |
| `TrialCutGeometry180.lean` | The same as `TrialCentralCuts180.lean` |
| `TrialOrdinaryCuts180.lean` | Adapted from Harman modules of `b77bf175…` and from the OpenAI PrimeGaps186 proof |
| `TrialRetainedBoxSum180.lean` | Adapted from `HarmanHBSelected182` (`b77bf175…`); credits Apache-2.0 PrimeGaps186 |
| `TrialRetainedPrimeBoxes180.lean` | Adapted from `HarmanT3Distribution182` (`b77bf175…`); credits Apache-2.0 PrimeGaps186 |
| `TrialRetainedCoefficients180.lean` | Adapts `HarmanHBSelected182` (`b77bf175…`) |
| `TrialThreePrimeBoxes180.lean` | Adapted from the five-prime box proof of OpenAI PrimeGaps186 (Apache 2.0) |
| `TrialSiftedInterface180.lean` | Definitions follow `HarmanData182` (`b77bf175…`) and Apache-2.0 PrimeGaps186 |
| `TrialModerateSquares180.lean` | Specializes `SquareDivisorSaving182.square_supported_log_saving182` (`b77bf175…`) |
| `TrialIncidence180.lean` | Specializes the upstream incidence lemmas (`b77bf175…`) |
| `TrialLiteralDensity180.lean` | Applies the affine-null argument of the Apache-2.0 PrimeGaps186 source (docstring of `affine_null`) |

Four of these headers say that the Apache 2.0 text is retained at `tmp/prime-gap-upstream/LICENSE-OpenAI`. That path is not part of this archive; the same Apache License 2.0 text is in `LICENSE-CODE`. No file in `lean/proof` carries a separate copyright line.

## External numerical package used by the checks

The default run of `checks/verify_certificates.sh` re-executes steps that import programs from the public numerical package of the 182 development (release `external-numerics-20260909` of `romyar1/prime-gaps-lean`). That package is not redistributed here. `checks/data/fetch_h1_backend.py` downloads it from its public release and verifies its SHA-256. Its authorship and licenses are those stated by the upstream project.
