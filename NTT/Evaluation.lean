import NTT.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Evaluation of a polynomial class modulo X^q−1 at the q powers of a
primitive root. The resulting equivalence agrees with coefficient evaluation. -/
namespace NTT

open Polynomial

noncomputable section

variable {K : Type*} [Field K] {q : ℕ} {γ : K}

abbrev CyclicAlgebra (K : Type*) [Field K] (q : ℕ) :=
  AdjoinRoot ((X : K[X]) ^ q - 1)

private theorem eqn_at_power (hγ : IsPrimitiveRoot γ q) (t : Fin q) :
    (((X : K[X]) ^ q - 1).eval₂ (AlgHom.id K K) (γ ^ t.val)) = 0 := by
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
  rw [← pow_mul, Nat.mul_comm t.val, pow_mul, hγ.pow_eq_one, one_pow, sub_self]

def quotientEval (hγ : IsPrimitiveRoot γ q) : CyclicAlgebra K q →ₗ[K] (Fin q → K) :=
  LinearMap.pi fun t =>
    (AdjoinRoot.liftAlgHom _ (AlgHom.id K K) (γ ^ t.val) (eqn_at_power hγ t)).toLinearMap

@[simp] theorem quotientEval_mk (hγ : IsPrimitiveRoot γ q) (f : K[X]) (t : Fin q) :
    quotientEval hγ (AdjoinRoot.mk (X ^ q - 1) f) t = f.eval (γ ^ t.val) := rfl

/-- The evaluations of the canonical sparse sum have the Fourier matrix entries. -/
theorem quotientEval_coeffs (hγ : IsPrimitiveRoot γ q) (c : Fin q → K) :
    quotientEval hγ (AdjoinRoot.mk (X ^ q - 1) (∑ i, C (c i) * X ^ i.val)) = evalVec γ c := by
  funext t
  rw [quotientEval_mk, ← coe_evalRingHom, map_sum]
  simp [evalVec, pow_mul]

variable [NeZero q]

/-- Proposition on the evaluation isomorphism in the paper. -/
def quotientEvaluationEquiv (hγ : IsPrimitiveRoot γ q) :
    CyclicAlgebra K q ≃ₗ[K] (Fin q → K) := by
  have hm : ((X : K[X]) ^ q - 1).Monic := by
    simpa using (monic_X_pow_sub_C (1 : K) (NeZero.ne q))
  letI : Module.Finite K (CyclicAlgebra K q) := Module.Finite.of_basis (AdjoinRoot.powerBasis' hm).basis
  have hdim : Module.finrank K (CyclicAlgebra K q) = Module.finrank K (Fin q → K) := by
    rw [(AdjoinRoot.powerBasis' hm).finrank, Module.finrank_pi, Fintype.card_fin]
    change ((X : K[X]) ^ q - 1).natDegree = q
    simpa using (natDegree_X_pow_sub_C (r := (1 : K)) (n := q))
  have hs : Function.Surjective (quotientEval hγ) := by
    intro v
    exact ⟨_, (quotientEval_coeffs hγ (ntt hγ v)).trans (evalVec_ntt hγ v)⟩
  exact LinearEquiv.ofBijective _ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs, hs⟩

@[simp] theorem quotientEvaluationEquiv_mk (hγ : IsPrimitiveRoot γ q) (f : K[X]) (t : Fin q) :
    quotientEvaluationEquiv hγ (AdjoinRoot.mk (X ^ q - 1) f) t = f.eval (γ ^ t.val) := rfl

/-- The inverse on quotient classes has exactly the coefficients of the vector NTT. -/
@[simp] theorem quotientEvaluationEquiv_symm (hγ : IsPrimitiveRoot γ q) (v : Fin q → K) :
    (quotientEvaluationEquiv hγ).symm v =
      AdjoinRoot.mk (X ^ q - 1) (∑ i, C (ntt hγ v i) * X ^ i.val) := by
  apply (quotientEvaluationEquiv hγ).injective
  rw [LinearEquiv.apply_symm_apply]
  exact ((quotientEval_coeffs hγ (ntt hγ v)).trans (evalVec_ntt hγ v)).symm

end

end NTT
