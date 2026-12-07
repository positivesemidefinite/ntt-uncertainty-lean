import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

namespace NTT

open scoped BigOperators ComplexConjugate
open Polynomial

private theorem sum_kernel {q : ℕ} (hq : q ≠ 0) {ω : ℂ} (hω : IsPrimitiveRoot ω q)
    (i j : Fin q) :
    (∑ t : Fin q, (ω ^ i.val / ω ^ j.val) ^ t.val) = if i = j then (q : ℂ) else 0 := by
  classical
  have hn := hω.ne_zero hq
  by_cases he : i = j
  · subst j
    simp [hn]
  · rw [if_neg he, Fin.sum_univ_eq_sum_range]
    let r := ω ^ i.val / ω ^ j.val
    have hr : r ≠ 1 := fun e => he (Fin.ext (hω.pow_inj i.isLt j.isLt
      ((div_eq_one_iff_eq (pow_ne_zero _ hn)).1 e)))
    have hrq : r ^ q = 1 := by
      simp only [r, div_pow, ← pow_mul]
      rw [mul_comm i.val q, mul_comm j.val q, pow_mul, pow_mul, hω.pow_eq_one]
      simp
    change (∑ i ∈ Finset.range q, r ^ i) = 0
    rw [geom_sum_eq hr, hrq]; simp

private theorem full_root_energy {q : ℕ} (hq : q ≠ 0) {ω : ℂ} (hω : IsPrimitiveRoot ω q)
    (c : Fin q → ℤ) :
    (∑ t : Fin q, ‖∑ i, (c i : ℂ) * (ω ^ t.val) ^ i.val‖ ^ 2) =
      (q : ℝ) * ∑ i, (c i : ℝ) ^ 2 := by
  classical
  let v (i t : Fin q) : ℂ := (c i : ℂ) * (ω ^ t.val) ^ i.val
  have hc : conj ω = ω⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hω.norm'_eq_one hq]
    simp
  have hterm (i j t : Fin q) :
      v i t * conj (v j t) = ((c i : ℂ) * c j) * (ω ^ i.val / ω ^ j.val) ^ t.val := by
    simp only [v, map_mul, map_pow, map_intCast, hc, div_eq_mul_inv, inv_pow, ← pow_mul]
    rw [mul_comm t.val i.val, mul_comm t.val j.val]
    ring
  apply Complex.ofReal_injective
  push_cast
  change (∑ t : Fin q, (‖∑ i, v i t‖ : ℂ) ^ 2) = _
  calc
    _ = ∑ t : Fin q, (∑ i, v i t) * conj (∑ i, v i t) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    _ = ∑ i, ∑ j, ((c i : ℂ) * c j) * ∑ t : Fin q, (ω ^ i.val / ω ^ j.val) ^ t.val := by
      simp only [map_sum, Finset.sum_mul, Finset.mul_sum, hterm]
      conv_rhs => rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [sum_kernel hq hω]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Parseval on all q-th roots, with the nonnegative contribution at 1 discarded. -/
theorem primitive_root_energy_le {q : ℕ} (hq : q.Prime) (c : Fin q → ℤ) :
    (∑ z ∈ primitiveRoots q ℂ, ‖∑ i, (c i : ℂ) * z ^ i.val‖ ^ 2) ≤
      (q : ℝ) * ∑ i, (c i : ℝ) ^ 2 := by
  classical
  letI : NeZero q := ⟨hq.ne_zero⟩
  let ω := Complex.exp (2 * Real.pi * Complex.I / q)
  have hω : IsPrimitiveRoot ω q := Complex.isPrimitiveRoot_exp q hq.ne_zero
  let f (z : ℂ) := ‖∑ i, (c i : ℂ) * z ^ i.val‖ ^ 2
  let e (i : Fin q) := ω ^ i.val
  have sub : primitiveRoots q ℂ ⊆ Finset.univ.image e := by
    intro z hz
    obtain ⟨a, ha, he⟩ := hω.eq_pow_of_pow_eq_one
      (isPrimitiveRoot_of_mem_primitiveRoots hz).pow_eq_one
    exact Finset.mem_image.mpr ⟨⟨a,ha⟩, Finset.mem_univ _, he⟩
  calc
    _ ≤ ∑ z ∈ Finset.univ.image e, f z :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
    _ = ∑ i : Fin q, f (e i) := Finset.sum_image fun i _ j _ he =>
      Fin.ext (hω.pow_inj i.isLt j.isLt he)
    _ = _ := full_root_energy hq.ne_zero hω c

end NTT
