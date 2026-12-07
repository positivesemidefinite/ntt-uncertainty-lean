import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace NTT

open Filter

/-- Two uniform large-modulus estimates used to pass from the von Mangoldt
function to ordinary prime counts. -/
theorem modulus_asymptotics :
    ∀ᶠ q : ℕ in atTop, (q : ℝ)^4 / 2 ≤ Chebyshev.psi (q^4 : ℕ) ∧
      2 * Real.sqrt ((q:ℝ)^4) * Real.log ((q:ℝ)^4) ≤ (q:ℝ)^3/8 := by
  have H := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 64))
  filter_upwards [H, eventually_ge_atTop (5:ℕ)] with q H hq
  have hq5 : (5:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 ≤ (q:ℝ) := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hq0, abs_of_nonneg hlog] at H
  constructor
  · have Hpsi := Chebyshev.psi_ge (q^4)
    push_cast at Hpsi ⊢
    have hg : Real.log ((q:ℝ)^4+1) ≤ 4*q := calc
      _ ≤ Real.log (((q:ℝ)+1)^4) := Real.log_le_log (by positivity)
        (by nlinarith [sq_nonneg (q:ℝ), pow_nonneg hq0 3])
      _ = 4 * Real.log ((q:ℝ)+1) := by rw [Real.log_pow]; norm_num
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show 0<(q:ℝ)+1 by positivity)]
    have hb : (3:ℝ)/5 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hcube : 125 ≤ (q:ℝ)^3 := by
      exact (by norm_num : (125:ℝ) = 5^3) ▸ pow_le_pow_left₀ (by norm_num) hq5 3
    nlinarith [mul_le_mul_of_nonneg_left hb (pow_nonneg hq0 4),
      mul_le_mul_of_nonneg_left hcube hq0]
  · have hs : Real.sqrt ((q:ℝ)^4) = (q:ℝ)^2 := by
      rw [show (q:ℝ)^4 = ((q:ℝ)^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
    rw [hs, Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_left H (sq_nonneg (q:ℝ))]

end NTT
