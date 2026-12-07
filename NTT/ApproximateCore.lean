import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

open scoped BigOperators
open Polynomial

namespace NTT

/-- An integral vector, read as the coefficients in increasing order of degree. -/
noncomputable def coeffPolynomial {q : ℕ} (c : Fin q → ℤ) : ℤ[X] :=
  ∑ i, C (c i) * X ^ i.val

@[simp] theorem eval_coeffPolynomial {K : Type*} [CommRing K] {q : ℕ} (c : Fin q → ℤ)
    (z : K) : ((coeffPolynomial c).map (Int.castRingHom K)).eval z =
      ∑ i, (c i : K) * z ^ i.val := by
  classical
  simp [coeffPolynomial, Polynomial.map_sum, Polynomial.eval_finsetSum]

/-- Poisson's product formula for the integral cyclotomic resultant. -/
theorem cyclotomic_resultant_product {q : ℕ} (hq : q ≠ 0) (F : ℤ[X]) :
    (((cyclotomic q ℤ).resultant F q.totient F.natDegree : ℤ) : ℂ) =
      ∏ z ∈ primitiveRoots q ℂ, (F.map (Int.castRingHom ℂ)).eval z := by
  classical
  letI : NeZero q := ⟨hq⟩
  have h := resultant_eq_prod_eval (cyclotomic q ℂ) (F.map (Int.castRingHom ℂ))
    F.natDegree natDegree_map_le (IsAlgClosed.splits _)
  rw [natDegree_cyclotomic, (cyclotomic.monic q ℂ).leadingCoeff, one_pow, one_mul,
    cyclotomic.roots_eq_primitiveRoots_val] at h
  change (Int.castRingHom ℂ) _ = _
  rw [← resultant_map_map, map_cyclotomic]
  exact h

theorem cyclotomic_resultant_bounds {q : ℕ} (hq : q.Prime) (F : ℤ[X]) (B : ℝ)
    (hne : ∀ z : ℂ, IsPrimitiveRoot z q → (F.map (Int.castRingHom ℂ)).eval z ≠ 0)
    (hB : ∀ z : ℂ, IsPrimitiveRoot z q → ‖(F.map (Int.castRingHom ℂ)).eval z‖ ≤ B) :
    (cyclotomic q ℤ).resultant F q.totient F.natDegree ≠ 0 ∧
    ((((cyclotomic q ℤ).resultant F q.totient F.natDegree).natAbs : ℕ) : ℝ) ≤
      B ^ (q - 1) := by
  classical
  have H := cyclotomic_resultant_product hq.ne_zero F
  constructor
  · intro hz
    rw [hz, Int.cast_zero] at H
    exact (Finset.prod_ne_zero_iff.mpr fun z hz' =>
      hne z (isPrimitiveRoot_of_mem_primitiveRoots hz')) H.symm
  · have H' := congrArg norm H
    rw [norm_prod] at H'
    calc
      _ = ∏ z ∈ primitiveRoots q ℂ, ‖(F.map (Int.castRingHom ℂ)).eval z‖ := by
        simpa [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs] using H'
      _ ≤ ∏ _z ∈ primitiveRoots q ℂ, B :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun z hz => hB z (isPrimitiveRoot_of_mem_primitiveRoots hz))
      _ = _ := by simp [Complex.card_primitiveRoots, Nat.totient_prime hq]

/-- A common root after reduction forces divisibility of the integer resultant. -/
theorem prime_dvd_cyclotomic_resultant {q p : ℕ} (hq : q.Prime)
    [Fact p.Prime] (F : ℤ[X]) {z : ZMod p} (hz : IsPrimitiveRoot z q)
    (hF : (F.map (Int.castRingHom (ZMod p))).eval z = 0) :
    (p : ℤ) ∣ (cyclotomic q ℤ).resultant F q.totient F.natDegree := by
  have ⟨A, D, _, _, h⟩ := exists_mul_add_mul_eq_C_resultant (cyclotomic q ℤ) F
    (le_of_eq (natDegree_cyclotomic _ _)) (le_refl _)
    (Or.inl (Nat.totient_pos.mpr hq.pos).ne')
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have h' := congrArg (fun f : ℤ[X] => (f.map (Int.castRingHom (ZMod p))).eval z) h
  have hc' : (cyclotomic q (ZMod p)).eval z = 0 := hz.isRoot_cyclotomic hq.pos
  simpa [hc', hF] using h'.symm

/-- Height bound on the number of primes admitting a primitive root where the reduction vanishes. -/
theorem badPrimes {q : ℕ} (hq : q.Prime) (F : ℤ[X]) (B : ℝ) (_hB : 1 ≤ B)
    (hne : ∀ z : ℂ, IsPrimitiveRoot z q → (F.map (Int.castRingHom ℂ)).eval z ≠ 0)
    (hnorm : ∀ z : ℂ, IsPrimitiveRoot z q → ‖(F.map (Int.castRingHom ℂ)).eval z‖ ≤ B) :
    ∃ S : Finset ℕ, (S.card : ℝ) ≤ ((q - 1 : ℕ) : ℝ) * Real.logb 2 B ∧
      ∀ p : ℕ, p.Prime → q ∣ p - 1 → (∃ z : ZMod p, IsPrimitiveRoot z q ∧
        (F.map (Int.castRingHom (ZMod p))).eval z = 0) → p ∈ S := by
  classical
  let N := ((cyclotomic q ℤ).resultant F q.totient F.natDegree).natAbs
  obtain ⟨hN, hsize⟩ := cyclotomic_resultant_bounds hq F B hne hnorm
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mpr hN
  refine ⟨N.primeFactors, ?_, ?_⟩
  · have h2nat : 2 ^ N.primeFactors.card ≤ N :=
      (Finset.pow_card_le_prod _ id 2 fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le).trans
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) (Nat.prod_primeFactors_dvd N))
    have h2real : (2 : ℝ) ^ N.primeFactors.card ≤ (N : ℝ) := by exact_mod_cast h2nat
    have H := Real.log_le_log (by positivity) (h2real.trans hsize)
    rw [Real.log_pow, Real.log_pow] at H
    rw [Real.logb, ← mul_div_assoc]
    exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr H
  · rintro p hp _ ⟨z, hz, hF⟩
    letI : Fact p.Prime := ⟨hp⟩
    exact Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp
      (prime_dvd_cyclotomic_resultant hq F hz hF), hN0⟩

/-- A nonzero vector with a zero coordinate cannot vanish at a primitive complex root. -/
theorem coeffPolynomial_ne_at_primitive {q : ℕ} (hq : q.Prime) (c : Fin q → ℤ)
    (hc : c ≠ 0) (hs : ∃ i, c i = 0) {z : ℂ} (hz : IsPrimitiveRoot z q) :
    ((coeffPolynomial c).map (Int.castRingHom ℂ)).eval z ≠ 0 := by
  rw [eval_coeffPolynomial]
  intro he
  have H := (hz.sum_eq_zero_iff_forall_eq_int hq c).mp he
  obtain ⟨i, hi⟩ := hs
  exact hc (funext fun j => (H j i).trans hi)

/-- Unit-circle triangle inequality for the polynomial formed from the coefficients. -/
theorem coeffPolynomial_norm_at_primitive {q : ℕ} (hq : q.Prime) (c : Fin q → ℤ)
    {z : ℂ} (hz : IsPrimitiveRoot z q) :
    ‖((coeffPolynomial c).map (Int.castRingHom ℂ)).eval z‖ ≤ ∑ i, |(c i : ℝ)| := by
  rw [eval_coeffPolynomial]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  simp [norm_pow, hz.norm'_eq_one hq.ne_zero]

end NTT
