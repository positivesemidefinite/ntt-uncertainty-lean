import NTT
import Lean.Util.CollectAxioms

/-! Check the transitive axiom dependencies of the paper's theorem statements.
Run `lake env lean Verify.lean` from the directory containing `lakefile.toml`. -/

open Lean Elab Command in
elab "check_foundations " declaration:ident : command => do
  let name ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo declaration
  let axioms ← Lean.collectAxioms name
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let extra := axioms.filter fun ax => !allowed.contains ax
  unless extra.isEmpty do
    throwErrorAt declaration "{name} depends on additional axioms {extra}"
  logInfo m!"{name} uses {axioms}"

check_foundations NTT.quotientEvaluationEquiv_symm
check_foundations NTT.additive_uncertainty
check_foundations NTT.chebotarev
check_foundations NTT.approximate_uncertainty
check_foundations NTT.bombieriVinogradov
check_foundations NTT.infinite_many_primes
check_foundations NTT.multiplicative_uncertainty
check_foundations NTT.nonuniform_strong_descartes_subgroup
check_foundations NTT.PIT.randomized_prime_test
check_foundations NTT.PIT.one_query_test_real_bounds
check_foundations NTT.approximate_hyperinvertibility
check_foundations NTT.weakDescartes_sparse
check_foundations NTT.weakDescartes_sparse_half
check_foundations NTT.PIT.liWu_soundness
check_foundations NTT.PIT.liWu_soundness_half
check_foundations NTT.PIT.liWu_test
