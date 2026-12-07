import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

open scoped BigOperators ComplexConjugate ComplexOrder
open Finset Matrix

namespace NTT

/-- Hadamard's bound for a square complex matrix with unimodular entries. -/
theorem norm_det_le_of_entries_norm_one {k : ℕ} (hk : 0 < k)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : ∀ i j, ‖A i j‖ = 1) :
    ‖A.det‖ ≤ (k : ℝ) ^ ((k : ℝ) / 2) := by
  let G := Aᴴ * A
  have hG : G.PosSemidef := posSemidef_conjTranspose_mul_self _
  let eig := hG.isHermitian.eigenvalues
  have heig (i) : 0 ≤ eig i := hG.eigenvalues_nonneg _
  have hh (i j) : conj (A j i) * A j i = 1 := by rw [Complex.conj_mul', hA]; norm_num
  have ht : G.trace = (k : ℂ) * k := by
    simp [G, trace, Matrix.diag, mul_apply, conjTranspose_apply, hh]
  have hs : ∑ i, eig i = (k : ℝ) * k := by
    have H := hG.isHermitian.trace_eq_sum_eigenvalues.symm.trans ht
    simpa [eig, Complex.mul_re] using congrArg Complex.re H
  have hd : (∏ i, eig i) = ‖A.det‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    calc
      _ = G.det := hG.isHermitian.det_eq_prod_eigenvalues.symm
      _ = _ := by
        dsimp only [G]
        rw [det_mul, det_conjTranspose, Complex.star_def, Complex.conj_mul']
  have kpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have ham := Real.geom_mean_le_arith_mean univ (fun _ : Fin k => (1 : ℝ)) eig
    (by simp) (by simpa using kpos) (fun i _ => heig i)
  simp [hs, kpos.ne', hd] at ham
  have han := Real.rpow_le_rpow (by positivity) ham kpos.le
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ kpos.ne', Real.rpow_one] at han
  have hpow : ((k : ℝ) ^ ((k : ℝ) / 2)) ^ 2 = (k : ℝ) ^ (k : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul kpos.le]
    congr 1
    norm_num
  nlinarith [hpow, Real.rpow_nonneg kpos.le ((k : ℝ) / 2)]

/-- Finite Markov inequality in the form needed to retain at least half the primes.
The strict complement accounts for the case in which the sum is zero. -/
theorem half_le_card_filter_of_sum {α : Type*} (P : Finset α) (f : α → ℝ)
    (K : ℝ) (hf : ∀ p ∈ P, 0 ≤ f p) (hK : 0 ≤ K)
    (hs : 2 * ∑ p ∈ P, f p ≤ P.card * K) :
    P.card ≤ 2 * (P.filter fun p => f p ≤ K).card := by
  classical
  by_contra! h
  let B := P.filter fun p => ¬ f p ≤ K
  have hp := P.card_filter_add_card_filter_not (fun p => f p ≤ K)
  change _ + B.card = P.card at hp
  have hB : B.Nonempty := card_pos.mp (by omega)
  have hc : (P.card : ℝ) ≤ 2 * B.card := by exact_mod_cast (show P.card ≤ 2 * B.card by omega)
  have hlt : ∑ _p ∈ B, K < ∑ p ∈ B, f p :=
    sum_lt_sum_of_nonempty hB fun p hp => lt_of_not_ge (mem_filter.mp hp).2
  have hsub : B ⊆ P := filter_subset _ _
  have hsum := sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hf p hp
  simp at hlt
  nlinarith [mul_le_mul_of_nonneg_right hc hK]

/-- Double-count a relation between a finite sample space and a finite set of primes. -/
theorem sum_card_filter_le {α β : Type*} (P : Finset α) (S : Finset β)
    (bad : α → β → Prop) [∀ p, DecidablePred (bad p)] [∀ s, DecidablePred (fun p => bad p s)]
    (B : ℝ) (h : ∀ s ∈ S, ((P.filter fun p => bad p s).card : ℝ) ≤ B) :
    ∑ p ∈ P, ((S.filter (bad p)).card : ℝ) ≤ S.card * B := by
  classical
  have hswap : ∑ p ∈ P, (S.filter (bad p)).card =
      ∑ s ∈ S, (P.filter fun p => bad p s).card := by
    simp_rw [card_filter]
    exact sum_comm
  have heq : ∑ p ∈ P, ((S.filter (bad p)).card : ℝ) =
      ∑ s ∈ S, ((P.filter fun p => bad p s).card : ℝ) := by exact_mod_cast hswap
  rw [heq]
  simpa using sum_le_sum h

end NTT
