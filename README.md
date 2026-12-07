# Uncertainty Principles for the Number Theoretic Transform

Lean 4 formalization of all nine theorem statements in the body and appendices of *Uncertainty Principles for the Number Theoretic Transform* by Giulio Malavolta and Alon Rosen. [Paper on arXiv](https://arxiv.org/abs/2606.08662)

## Verify the proofs

Install [elan](https://lean-lang.org/install/) and run these commands from the repository root. The project selects Lean 4.32.1 and the manifest pins mathlib and its dependencies.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

[Verify.lean](Verify.lean) checks the transitive axiom dependencies of 16 declarations. The audit fails if any of them uses an axiom outside `propext`, `Classical.choice`, and `Quot.sound`. [GitHub Actions](.github/workflows/verify.yml) runs the build and audit on pushes and pull requests.

## Theorem index

[NTT.lean](NTT.lean) imports the following results in one module.

| Manuscript theorem | Lean declaration |
| --- | --- |
| Additive uncertainty | [`NTT.additive_uncertainty`](NTT/Additive.lean) |
| Hyperinvertibility of Fourier matrices (Chebotarëv) | [`NTT.chebotarev`](NTT/Chebotarev.lean) |
| Approximate uncertainty | [`NTT.approximate_uncertainty`](NTT/Approximate.lean) |
| Bombieri–Vinogradov | [`NTT.bombieriVinogradov`](NTT/BombieriVinogradov.lean) |
| Multiplicative uncertainty | [`NTT.multiplicative_uncertainty`](NTT/Multiplicative.lean) |
| Nonuniform strong Descartes rule | [`NTT.nonuniform_strong_descartes_subgroup`](NTT/StrongDescartes.lean) |
| Soundness, including perfect completeness | [`NTT.PIT.one_query_test_real_bounds`](NTT/PITRealBounds.lean) |
| Approximate hyperinvertibility | [`NTT.approximate_hyperinvertibility`](NTT/Hyperinvertibility.lean) |
| Weak Descartes | [`NTT.weakDescartes_sparse` and `NTT.weakDescartes_sparse_half`](NTT/SparseWeakDescartes.lean) |

The admissible-primes lemma proves that infinitely many prime orders satisfy the counting hypothesis in Approximate Uncertainty and Soundness. Appendix B also proves two soundness estimates for the fixed-prime Li–Wu test. See [`NTT.infinite_many_primes`](NTT/Admissible.lean) and [`NTT.PIT.liWu_test`](NTT/LiWu.lean).

The strong Descartes statement explicitly requires at least one term. With zero terms the polynomial vanishes on the whole subgroup. In Bombieri–Vinogradov each modulus may choose its own reduced residue and real endpoint. The PIT identity predicate quantifies over the common real domain of the rational exponents.

## Analytic number theory sources

The repository includes the 23 Lean modules for the analytic estimates used in the Bombieri–Vinogradov proof. Lake resolves them from the local `vendor` directory. [Sources](vendor/PrimeGap176/Upstream) · [Apache 2.0 license for the vendored code](vendor/LICENSE-Apache-2.0.txt) · [PrimeGaps186 attribution](vendor/NOTICE-PrimeGaps186.md) · [Upstream notice](vendor/NOTICE-Upstream.md)
