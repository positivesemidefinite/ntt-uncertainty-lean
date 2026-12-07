import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Defs

/-! # Evaluation and the number-theoretic transform
Vectors are indexed by the representatives 0 through q−1. The NTT maps
evaluations to coefficients, in the convention of the paper. -/

namespace NTT

open scoped BigOperators

noncomputable section

def support {q : ℕ} {K : Type*} [Zero K] (v : Fin q → K) : Finset (Fin q) := by
  classical
  exact Finset.univ.filter (fun i => v i ≠ 0)

@[simp] theorem mem_support {q : ℕ} {K : Type*} [Zero K] (v : Fin q → K) (i : Fin q) :
    i ∈ support v ↔ v i ≠ 0 := by classical simp [support]

def evalVec {q : ℕ} {K : Type*} [CommSemiring K] (γ : K) (c : Fin q → K) (t : Fin q) : K :=
  ∑ i, c i * γ ^ (t.val * i.val)

def admissiblePrimes (q : ℕ) : Finset ℕ :=
  (Finset.range (q^4+1)).filter (fun p => p.Prime ∧ q ∣ p-1)

def ManyPrimes (q : ℕ) : Prop :=
  (q:ℝ)^3 / (32 * Real.log q) ≤ (admissiblePrimes q).card

variable {q : ℕ} {K : Type*} [Field K] {γ : K}

theorem primitivePowers_injective (hγ : IsPrimitiveRoot γ q) :
    Function.Injective (fun i : Fin q => γ ^ i.val) :=
  fun i j h => Fin.ext (hγ.pow_inj i.isLt j.isLt h)

def evaluationEquiv (hγ : IsPrimitiveRoot γ q) : (Fin q → K) ≃ₗ[K] (Fin q → K) :=
  LinearEquiv.ofInjectiveEndo (Matrix.vandermonde (fun i : Fin q => γ ^ i.val)).toLin'
    (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr (primitivePowers_injective hγ)))))

@[simp] theorem evaluationEquiv_apply (hγ : IsPrimitiveRoot γ q) (c : Fin q → K) :
    evaluationEquiv hγ c = evalVec γ c := by
  funext t
  change (∑ i : Fin q, (γ ^ t.val) ^ i.val * c i) = _
  simp only [evalVec, pow_mul, mul_comm]

def ntt (hγ : IsPrimitiveRoot γ q) : (Fin q → K) ≃ₗ[K] (Fin q → K) :=
  (evaluationEquiv hγ).symm

@[simp] theorem ntt_evalVec (hγ : IsPrimitiveRoot γ q) (c : Fin q → K) :
    ntt hγ (evalVec γ c) = c := by
  rw [← evaluationEquiv_apply hγ]
  exact (evaluationEquiv hγ).symm_apply_apply _

@[simp] theorem evalVec_ntt (hγ : IsPrimitiveRoot γ q) (v : Fin q → K) :
    evalVec γ (ntt hγ v) = v := by
  rw [← evaluationEquiv_apply hγ]
  exact (evaluationEquiv hγ).apply_symm_apply _

end

end NTT
