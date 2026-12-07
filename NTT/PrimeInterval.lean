import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace NTT

open Filter

/-- A fixed-ratio interval contains enough primes for the averaging argument.
Chebyshev's explicit bounds suffice. -/
theorem eventually_many_primes_interval :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) / Real.log N ≤
      (((Finset.Icc N (100*N)).filter Nat.Prime).card : ℝ) := by
  have H := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  filter_upwards [H, eventually_ge_atTop (100 : ℕ)] with N hu hN
  simp only [Nat.floor_natCast] at hu
  have hn : (100 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0 < (N : ℝ) := by linarith
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have h100L : 0 < Real.log (100*(N:ℝ)) := Real.log_pos (by linarith)
  have hL100 : Real.log (100*(N:ℝ)) ≤ 2 * Real.log N := by
    rw [Real.log_mul (by norm_num) hn0.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 100) hn]
  have hLadd : Real.log (100*(N:ℝ)+1) ≤ 2 * N := calc
    _ ≤ Real.log (((N:ℝ)+1)^2) := Real.log_le_log (by positivity)
      (by nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hn)])
    _ = 2 * Real.log ((N:ℝ)+1) := by rw [Real.log_pow]; norm_num
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show 0<(N:ℝ)+1 by positivity)]
  have hl := Chebyshev.pi_ge (100 * N)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hl
  have hl' := (div_le_iff₀ h100L).mp hl
  have h2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlow : 20 * (N:ℝ) ≤ ↑((100*N).primeCounting) * Real.log N := by
    linarith only [hl', hLadd, hn0, mul_le_mul_of_nonneg_left h2 hn0.le,
      mul_le_mul_of_nonneg_left hL100 (Nat.cast_nonneg (α:=ℝ) ((100*N).primeCounting))]
  have hupper := (le_div_iff₀ hL).mp hu
  have h4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    linarith
  have hhi : ↑N.primeCounting * Real.log N ≤ 4 * (N : ℝ) := by
    linarith only [hupper,mul_le_mul_of_nonneg_right h4 hn0.le]
  let S := (Finset.Icc N (100*N)).filter Nat.Prime
  have hsub : (100*N).primesLE ⊆ N.primesLE ∪ S := by
    intro p hp
    obtain ⟨hb,hp⟩ := Nat.mem_primesLE.mp hp
    by_cases h : p ≤ N
    · exact Finset.mem_union.mpr (.inl (Nat.mem_primesLE.mpr ⟨h,hp⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.le_of_not_ge h,hb⟩,hp⟩))
  have hcov := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hcov
  have hc : ((100*N).primeCounting : ℝ) ≤ (N.primeCounting : ℝ) + S.card := by
    exact_mod_cast hcov
  change _ ≤ (S.card : ℝ)
  rw [div_le_iff₀ hL]
  linarith only [hlow,hhi,hn0,mul_le_mul_of_nonneg_right hc hL.le]

end NTT
