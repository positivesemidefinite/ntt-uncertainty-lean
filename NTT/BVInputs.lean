import PrimeGap176.Upstream.OrdinaryPrincipalPNT
import PrimeGap176.Upstream.OrdinaryConductorCommon
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! The principal-character and reciprocal-totient estimates needed to
pass from the centered arithmetic-progression estimate to y/φ(q). -/

namespace NTT

open Filter Real

theorem sum_inv_totient_le (X : ℕ) (hX : 2 ≤ X) :
    (∑ q ∈ Finset.Icc 1 X, ((q.totient : ℝ)⁻¹)) ≤ 4 * (1 + Real.log X) := by
  have he : Finset.Icc 1 X = Finset.Ioc 0 X := by ext; simp; omega
  rw [he]
  exact PrimeGap186.reciprocalTotientPrefix_le_four_mul_one_add_log (by omega)

private theorem eventually_log_pow_le_sqrt (j : ℕ) :
    ∀ᶠ X : ℕ in atTop, Real.log X ^ j ≤ Real.sqrt X := by
  have h := (isLittleO_log_rpow_rpow_atTop (j : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually h,
    eventually_ge_atTop (1 : ℕ)] with X hx hX
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast hX)
  simpa [Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg hl,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _)] using hx

private theorem eventually_log_pow_mul_exp_le (j : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop,
      (Real.log X)^j * Real.exp (-(c/2) * Real.sqrt (Real.log X)) ≤ 1 := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2*j : ℕ) : ℝ) (c/2)
    (by positivity)).eventually_le_const (by norm_num : (0:ℝ) < 1)
  have ht := Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [ht.eventually h, eventually_ge_atTop (1 : ℕ)] with X hx hX
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast hX)
  change (Real.sqrt (Real.log X)) ^ ((2*j : ℕ) : ℝ) * _ ≤ 1 at hx
  rwa [Real.rpow_natCast, pow_mul, Real.sq_sqrt hl] at hx

/-- The uniform principal-character error on the whole interval [0,X],
with an arbitrary logarithmic saving. -/
theorem pnt_log_saving (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop, ∀ y : ℕ, y ≤ X →
      |Chebyshev.psi (y : ℝ) - (y : ℝ)| ≤ K * X / (Real.log X)^j := by
  obtain ⟨C,c,hC,hc,X₀,_,hP⟩ :=
    PrimeGap186.exists_abs_chebyshevPsi_sub_natCast_le_exp_neg_sqrtLog
  let K := max C (Real.log 4 + 5)
  have hK : 0 ≤ K := hC.le.trans (le_max_left ..)
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_log_pow_le_sqrt j, eventually_log_pow_mul_exp_le j c hc,
    eventually_ge_atTop (2 : ℕ), (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (X₀ : ℝ)]
    with X hlog hex hX hcut
  intro y hy
  have hX' : (1 : ℝ) < X := by exact_mod_cast hX
  have hlog' := Real.log_pos hX'
  have hy0 : 0 ≤ (y : ℝ) := by positivity
  apply (le_div_iff₀ (pow_pos hlog' j)).mpr
  by_cases hsmall : (y : ℝ) ≤ Real.sqrt X
  · have H : |Chebyshev.psi (y : ℝ) - (y : ℝ)| ≤ (Real.log 4 + 5) * y := by
      apply abs_le.mpr
      constructor
      · linarith only [Chebyshev.psi_nonneg y, hy0,
          mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)) hy0]
      · linarith only [Chebyshev.psi_le_const_mul_self hy0, hy0]
    have H' : |Chebyshev.psi (y : ℝ) - (y : ℝ)| ≤ K * Real.sqrt X :=
      H.trans (mul_le_mul (le_max_right ..) hsmall hy0 hK)
    calc
      _ ≤ (K * Real.sqrt X) * Real.sqrt X := mul_le_mul H' hlog (by positivity) (by positivity)
      _ = K * X := by rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
  · replace hsmall := lt_of_not_ge hsmall
    have hcut' : X₀ ≤ y := by exact_mod_cast hcut.trans hsmall.le
    have hl : Real.log X / 2 ≤ Real.log y := by
      rw [← Real.log_sqrt (by positivity)]
      exact Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) hsmall.le
    have hsy : 0 ≤ Real.log y := by linarith
    have hs : Real.sqrt (Real.log X) ≤ 2 * Real.sqrt (Real.log y) := by
      nlinarith [Real.sq_sqrt hlog'.le, Real.sq_sqrt hsy, Real.sqrt_nonneg (Real.log X),
        Real.sqrt_nonneg (Real.log y)]
    have he : Real.exp (-c * Real.sqrt (Real.log y)) ≤
        Real.exp (-(c/2) * Real.sqrt (Real.log X)) := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hs hc.le])
    have hx : (y : ℝ) ≤ X := by exact_mod_cast hy
    calc
      _ ≤ C * ((X : ℝ) * Real.exp (-(c/2) * Real.sqrt (Real.log X))) * (Real.log X)^j := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (hP y hcut').trans (mul_le_mul_of_nonneg_left (mul_le_mul hx he (by positivity) (by positivity)) hC.le)
      _ = (C * X) * ((Real.log X)^j * Real.exp (-(c/2) * Real.sqrt (Real.log X))) := by ring
      _ ≤ (C * X) * 1 := mul_le_mul_of_nonneg_left hex (by positivity)
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)

end NTT
