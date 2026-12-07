import NTT.RandomizedPrimeTest

namespace NTT.PIT

open MvPolynomial
open scoped BigOperators

/-- The randomized-prime test, allowing real upper bounds on the degree and
on the absolute values of the integer coefficients. -/
theorem one_query_test_real_bounds {q n k : ℕ} [hq : Fact q.Prime] (P : Input n k)
    (hm : ManyPrimes q) (hc : P.Condensed) (d w : ℝ)
    (hd : ∀ j, ((P.f j).totalDegree : ℝ) ≤ d ∧ ((P.g j).totalDegree : ℝ) ≤ d ∧
      ((P.h j).totalDegree : ℝ) ≤ d)
    (hh : (∀ j, (∀ m, |(((P.f j).coeff m : ℤ) : ℝ)| ≤ w) ∧ (∀ m, |(((P.h j).coeff m : ℤ) : ℝ)| ≤ w)) ∧
      ∀ i j, i ≠ j → ∀ m, |(((P.cross i j).coeff m : ℤ) : ℝ)| ≤ w)
    (hw : 2 ≤ w) (hsize : 2*(k:ℝ)*w < q) :
    (P.RealZero → randomizedPrimeAcceptance (q := q) P = 1) ∧
      (¬ P.RealZero → randomizedPrimeAcceptance (q := q) P ≤
        (k:ℝ)*d/q + 2*d*(k.choose 2)/q + d/((q:ℝ)+1) + 1/q +
          32*((q:ℝ)-1)*Real.log ((k:ℝ)*w)/(q:ℝ)^4) := by
  have hw0 : 0 ≤ w := by linarith
  have hwfloor := Nat.floor_le hw0
  have h2 : 2 ≤ ⌊w⌋₊ := Nat.le_floor (by simpa using hw)
  have hqf : 2*k*⌊w⌋₊ < q := by
    exact_mod_cast (mul_le_mul_of_nonneg_left hwfloor
      (show 0 ≤ (2:ℝ)*k by positivity)).trans_lt hsize
  have hhf {a : ℤ} (ha : |(a:ℝ)| ≤ w) : a.natAbs ≤ ⌊w⌋₊ := by
    apply Nat.le_floor
    simpa [← Int.cast_natCast (R:=ℝ), Int.natCast_natAbs] using ha
  have H := randomized_prime_test P hm hc (d := ⌊d⌋₊) (w := ⌊w⌋₊)
    (fun j => ⟨Nat.le_floor (hd j).1, Nat.le_floor (hd j).2.1, Nat.le_floor (hd j).2.2⟩)
    ⟨fun j => ⟨fun m => hhf ((hh.1 j).1 m), fun m => hhf ((hh.1 j).2 m)⟩,
      fun i j hij m => hhf (hh.2 i j hij m)⟩ h2 hqf
  refine ⟨H.1, fun hP => (H.2 hP).trans ?_⟩
  have hk : 0 < k := by
    by_contra! h
    obtain rfl : k = 0 := by omega
    exact hP (P.realZero_of_coefficients_zero fun i => i.elim0)
  have hd0 : 0 ≤ d := (Nat.cast_nonneg _).trans (hd ⟨0,hk⟩).1
  have hdfloor := Nat.floor_le hd0
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq.out.one_le
  have hkw : 0 < (k:ℝ) * (⌊w⌋₊ : ℝ) := mul_pos
    (by exact_mod_cast hk) (by exact_mod_cast (show 0 < ⌊w⌋₊ by omega))
  gcongr

end NTT.PIT
