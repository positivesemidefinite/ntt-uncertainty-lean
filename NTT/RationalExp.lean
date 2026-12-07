import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.Order.Filter.AtTopBot.Floor
import Mathlib.Tactic

/-! Linear independence of exponentials of distinct rationals over the integers,
using mathlib's Hermite approximation lemma. -/

namespace NTT.PIT
open Polynomial
open scoped BigOperators Nat
open Filter

/-- Clearing a fixed denominator in a polynomial of bounded degree. -/
private theorem polynomial_clear_denominator (D : ℕ) {r : ℚ} (u : ℤ)
    (hu : (D : ℚ) * r = u) (G : ℤ[X]) {m : ℕ} (hm : G.natDegree ≤ m) :
    ∃ z : ℤ, (D : ℂ)^m * aeval (r : ℂ) G = (z : ℂ) := by
  refine ⟨∑ j ∈ G.support, G.coeff j * u ^ j * (D : ℤ) ^ (m-j), ?_⟩
  have huv : (D : ℂ) * (r : ℂ) = u := by exact_mod_cast hu
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := (le_natDegree_of_mem_supp j hj).trans hm
  conv_lhs => rw [← Nat.sub_add_cancel hjm, pow_add]
  rw [← huv, mul_pow]
  simp only [eq_intCast]
  ring

/-- Hermite's rational-exponent case of the Lindemann--Weierstrass theorem. -/
theorem eq_zero_of_rational_exp_relation {k : ℕ} (r : Fin k → ℚ) (hr : Function.Injective r)
    (b : Fin k → ℤ) (rel : ∑ j, (b j : ℂ) * Complex.exp (r j : ℂ) = 0) :
    ∀ j, b j = 0 := by
  classical
  intro a
  by_contra hb
  let S := Finset.univ.erase a
  let t (j : Fin k) := r j - r a
  let D := ∏ j, (t j).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (t i).den_pos
  have hden (j : Fin k) : (t j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have ht (i : Fin k) (hi : i ∈ S) : t i ≠ 0 :=
    sub_ne_zero.mpr (hr.ne (Finset.ne_of_mem_erase hi))
  let F : ℤ[X] := ∏ j ∈ S, (C ((t j).den : ℤ) * X - C (t j).num)
  have hF : F.eval 0 ≠ 0 := by
    simp only [F, eval_prod, eval_sub, eval_mul, eval_C, eval_X, mul_zero, zero_sub]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    simpa using (Rat.num_ne_zero.mpr (ht i hi))
  have hroot (i : Fin k) (hi : i ∈ S) : (t i : ℂ) ∈ F.aroots ℂ := by
    apply mem_aroots.mpr ⟨fun h => hF (by simp [h]), ?_⟩
    simp only [F, map_prod, map_sub, map_mul, aeval_C, aeval_X]
    apply Finset.prod_eq_zero hi
    have hc := (Rat.num_div_den (t i)).symm
    have hd0 : ((t i).den : ℚ) ≠ 0 := by exact_mod_cast (t i).den_ne_zero
    have hh := (eq_div_iff hd0).mp hc
    simp only [eq_intCast, Int.cast_natCast]
    exact_mod_cast sub_eq_zero.mpr ((mul_comm _ _).trans hh)
  have hs : ∑ i ∈ S, (b i : ℂ) * Complex.exp (t i : ℂ) = -b a := by
    have hh := congrArg (fun z : ℂ => z * Complex.exp (-(r a : ℂ))) rel
    simp only [Finset.sum_mul, mul_assoc, ← Complex.exp_add, zero_mul] at hh
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)] at hh
    simp only [add_neg_cancel, Complex.exp_zero, mul_one] at hh
    simpa only [S, t, Rat.cast_sub, sub_eq_add_neg, Rat.cast_add, Rat.cast_neg] using eq_neg_of_add_eq_zero_left hh
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx F hF
  let B : ℝ := ∑ j ∈ S, ‖(b j : ℂ)‖
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (FloorSemiring.eventually_mul_pow_lt_factorial_sub B ((D : ℝ)^F.natDegree * c) 1)
  obtain ⟨p, hp, hpP⟩ := Nat.exists_infinite_primes (max N (max D (max (b a).natAbs (F.eval 0).natAbs) + 1) + 1)
  have hpN : N ≤ p := by omega
  have hpD : D < p := by omega
  have hpb : (b a).natAbs < p := by omega
  have hpF : (F.eval 0).natAbs < p := by omega
  obtain ⟨u, hpu, G, hG, happrox⟩ := hc p hpF hpP
  let m := p * F.natDegree
  have hz (i : Fin k) : ∃ z : ℤ, (D : ℂ)^m * aeval (t i : ℂ) G = z := by
    obtain ⟨e, he⟩ := hden i
    apply polynomial_clear_denominator D ((t i).num * e) _ G (hG.trans (Nat.sub_le ..))
    have ht' := (Rat.num_div_den (t i)).symm
    have hd' : ((t i).den : ℚ) ≠ 0 := by exact_mod_cast (t i).den_ne_zero
    have hh := (eq_div_iff hd').mp ht'
    push_cast
    rw [he, Nat.cast_mul]
    linear_combination (e : ℚ) * hh
  choose z hz using hz
  let I : ℤ := (D : ℤ)^m * u * b a + p * (∑ i ∈ S, b i * z i)
  have hI : I ≠ 0 := by
    intro hh
    have hpd : (p : ℤ) ∣ (D : ℤ)^m * u * b a := by
      change _ + _ = 0 at hh
      exact (dvd_add_left (dvd_mul_right (p : ℤ) _)).mp (hh ▸ dvd_zero _)
    have hDb : ¬ (p : ℤ) ∣ D := by
      exact fun he => (Nat.not_dvd_of_pos_of_lt hD hpD) (Int.natCast_dvd_natCast.mp he)
    have hbb : ¬ (p : ℤ) ∣ b a := fun hh =>
      hb (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (by simpa using hpb))
    rcases (Nat.prime_iff_prime_int.mp hpP).dvd_mul.mp hpd with h | h
    · rcases (Nat.prime_iff_prime_int.mp hpP).dvd_mul.mp h with h | h
      · exact hDb ((Nat.prime_iff_prime_int.mp hpP).dvd_of_dvd_pow h)
      · exact hpu h
    · exact hbb h
  have heq : ∑ i ∈ S, ((D : ℂ)^m * b i) *
      (u • Complex.exp (t i : ℂ) - p • aeval (t i : ℂ) G) = -(I : ℂ) := by
    simp only [zsmul_eq_mul, nsmul_eq_mul]
    calc
      _ = ((D : ℂ)^m * u) * (∑ i ∈ S, (b i : ℂ) * Complex.exp (t i : ℂ)) -
          p * ∑ i ∈ S, (b i : ℂ) * z i := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← hz i]
        ring
      _ = _ := by rw [hs]; simp [I]; ring
  have hbnd : ‖(I : ℂ)‖ ≤ (D : ℝ)^m * B * (c^p / (p-1)!) := by
    rw [← norm_neg (I : ℂ), ← heq]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i ∈ S, (D : ℝ)^m * ‖(b i : ℂ)‖ * (c^p / (p-1)!) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (happrox (hroot i hi)) (by positivity)
      _ = _ := by simp [B, Finset.sum_mul, Finset.mul_sum]
  have hlow : 1 ≤ ‖(I : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hI
  have hfac := hN p hpN
  have hfacpos : (0 : ℝ) < (p-1)! := by positivity
  have hlt : (D : ℝ)^m * B * (c ^ p / (p-1)!) < 1 := by
    rw [← mul_div_assoc, div_lt_one hfacpos]
    convert hfac using 1
    rw [mul_pow, ← pow_mul]
    dsimp [m]
    rw [Nat.mul_comm]
    ring
  exact (not_lt_of_ge hlow) (hbnd.trans_lt hlt)

end NTT.PIT
