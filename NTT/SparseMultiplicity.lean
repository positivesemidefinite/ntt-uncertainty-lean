import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring

/-! Frenkel's sparsity bound for the multiplicity of the root 1 in prime characteristic. -/

namespace NTT

open Polynomial

/-- Below the characteristic, the order of vanishing at 1 is smaller than the
number of nonzero coefficients. The operator `X d/dX - a` kills one coefficient
while reducing the required order of vanishing by at most one. -/
theorem multiplicity_lt_support_card {K : Type*} [CommRing K] [IsDomain K] {q : ℕ} [CharP K q] {k : ℕ}
    (D : K[X]) (hD : D ≠ 0) (hdeg : D.natDegree < q)
    (hdiv : (X - 1) ^ k ∣ D) : k < D.support.card := by
  classical
  induction k generalizing D with
  | zero => exact Finset.card_pos.mpr (support_nonempty.mpr hD)
  | succ k ih =>
    obtain ⟨a, ha⟩ := support_nonempty.mpr hD
    have root : D.eval 1 = 0 := by
      exact dvd_iff_isRoot.mp (by simpa using
        (dvd_pow_self (X - (1 : K[X])) (Nat.succ_ne_zero k)).trans hdiv)
    have hex : ∃ b ∈ D.support, b ≠ a := by
      by_contra! h
      have heq : D.support = {a} := by
        ext b
        simp only [Finset.mem_singleton]
        exact ⟨h b, fun hba => hba ▸ ha⟩
      rw [eval_eq_sum, Polynomial.sum, heq] at root
      exact mem_support_iff.mp ha (by simpa using root)
    obtain ⟨b, hb, hba⟩ := hex
    let E := X * D.derivative - C (a : K) * D
    have he (j : ℕ) : E.coeff j = ((j : K) - a) * D.coeff j := by
      cases j with
      | zero => simp [E]
      | succ j =>
        simp only [E, coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul]
        push_cast
        ring
    have hb' : (b : K) ≠ a := by
      intro h
      apply hba
      exact CharP.natCast_injOn_Iio K q
        ((le_natDegree_of_mem_supp _ hb).trans_lt hdeg)
        ((le_natDegree_of_mem_supp _ ha).trans_lt hdeg) h
    have hEn : E ≠ 0 := by
      intro hz
      have hn : E.coeff b ≠ 0 := by
        rw [he]
        exact mul_ne_zero (sub_ne_zero.mpr hb') (mem_support_iff.mp hb)
      exact hn (by simp [hz])
    have hsub : E.support ⊆ D.support := by
      intro j hj
      rw [mem_support_iff, he] at hj
      exact mem_support_iff.mpr (right_ne_zero_of_mul hj)
    have hsize : E.support.card < D.support.card := by
      apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨a, ha, ?_⟩)
      simp [mem_support_iff, he]
    have hEd : E.natDegree < q :=
      (le_natDegree_of_mem_supp _ (hsub (natDegree_mem_support_of_nonzero hEn))).trans_lt hdeg
    have hd' : (X - 1) ^ k ∣ D.derivative := by
      simpa using pow_sub_one_dvd_derivative_of_pow_dvd hdiv
    have hd : (X - 1) ^ k ∣ D := (pow_dvd_pow _ (Nat.le_succ k)).trans hdiv
    have hEdvd : (X - 1) ^ k ∣ E := dvd_sub (hd'.mul_left _) (hd.mul_left _)
    exact (Nat.succ_le_of_lt (ih E hEn hEd hEdvd)).trans_lt hsize

end NTT
