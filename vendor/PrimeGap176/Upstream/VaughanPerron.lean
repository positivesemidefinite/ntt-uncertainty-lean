/-
Adapted from OpenAI, PrimeGaps186 (Apache-2.0), commit 61340d0.
See LICENSE-Apache-2.0.txt and NOTICE-PrimeGaps186.md.
Ported selected declarations to Mathlib v4.32.1.
-/
import PrimeGap176.Upstream.VaughanDecomposition

/-! Perron integral estimates for a product cutoff in bilinear character sums. -/

noncomputable section

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff
open Set
open scoped Interval

theorem abs_integral_mul_sinc_sub_sign_pi_div_two_le_inv
    {T Y : ℝ} (hT : 0 < T) (hY : Y ≠ 0) :
    |(∫ t in (0 : ℝ)..T, Y * Real.sinc (Y * t)) -
      Real.sign Y * (Real.pi / 2)| ≤ (T * |Y|) ^ (-1 : ℤ) := by
  have hTY : T * Y ≠ 0 := mul_ne_zero hT.ne' hY
  have h := abs_integral_sinc_sub_sign_pi_div_two_le_inv_abs hTY
  have hsign : Real.sign (T * Y) = Real.sign Y := by
    rcases lt_or_gt_of_ne hY with hYneg | hYpos
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hT hYneg), Real.sign_of_neg hYneg]
    · rw [Real.sign_of_pos (mul_pos hT hYpos), Real.sign_of_pos hYpos]
  have hsub : (∫ t in (0 : ℝ)..T, Y * Real.sinc (Y * t)) =
      ∫ u in (0 : ℝ)..(T * Y), Real.sinc u := by
    rw [intervalIntegral.integral_const_mul]
    have hchange := intervalIntegral.mul_integral_comp_mul_left (f := Real.sinc) Y
      (a := (0 : ℝ)) (b := T)
    simp only [mul_zero, mul_comm] at hchange
    exact hchange
  rw [← hsub] at h
  simpa [hsign, abs_mul, abs_of_pos hT, mul_assoc,
    mul_comm, mul_left_comm] using h

noncomputable def symmetricPerronIntegrand (alpha beta t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((t * alpha : ℝ) : ℂ)) *
    ((beta * Real.sinc (beta * t) : ℝ) : ℂ)

noncomputable def pairedSincIntegrand (alpha beta t : ℝ) : ℝ :=
  (beta + alpha) * Real.sinc ((beta + alpha) * t) +
    (beta - alpha) * Real.sinc ((beta - alpha) * t)

theorem neg_I_mul_ofReal (x : ℝ) :
    -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring_nf

theorem mul_sinc_mul_eq (x t : ℝ) :
    x * Real.sinc (x * t) =
      if t = 0 then x else Real.sin (x * t) / t := by
  by_cases ht : t = 0
  · simp [ht]
  by_cases hx : x = 0
  · simp [hx, ht]
  rw [if_neg ht, Real.sinc_of_ne_zero (mul_ne_zero hx ht)]
  field_simp

theorem symmetricPerronIntegrand_add_neg (alpha beta t : ℝ) :
    symmetricPerronIntegrand alpha beta t +
        symmetricPerronIntegrand alpha beta (-t) =
      (pairedSincIntegrand alpha beta t : ℂ) := by
  rw [symmetricPerronIntegrand, symmetricPerronIntegrand,
    pairedSincIntegrand]
  rw [neg_I_mul_ofReal, neg_I_mul_ofReal]
  simp only [neg_mul, mul_neg, neg_neg, Complex.exp_ofReal_mul_I, Real.cos_neg,
    Real.sin_neg, Real.sinc_neg]
  simp_rw [mul_sinc_mul_eq]
  by_cases ht : t = 0
  · simp [ht]
  simp only [if_neg ht]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      mul_one, add_zero]
    field_simp [ht]
    calc
      Real.cos (t * alpha) * Real.sin (t * beta) * (1 + 1) =
          2 * Real.sin (t * beta) * Real.cos (t * alpha) := by ring_nf
      _ = Real.sin (t * beta - t * alpha) +
          Real.sin (t * beta + t * alpha) :=
        Real.two_mul_sin_mul_cos _ _
      _ = Real.sin (t * (beta + alpha)) +
          Real.sin (t * (beta - alpha)) := by
        rw [add_comm]
        congr 1 <;> ring_nf
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      add_zero]
    ring_nf

theorem continuous_symmetricPerronIntegrand (alpha beta : ℝ) :
    Continuous (symmetricPerronIntegrand alpha beta) := by
  unfold symmetricPerronIntegrand
  fun_prop

theorem integral_pairedSincIntegrand_eq (alpha beta T : ℝ) :
    (∫ t in (0 : ℝ)..T, pairedSincIntegrand alpha beta t) =
      (∫ t in (0 : ℝ)..T,
        (beta + alpha) * Real.sinc ((beta + alpha) * t)) +
      ∫ t in (0 : ℝ)..T,
        (beta - alpha) * Real.sinc ((beta - alpha) * t) := by
  unfold pairedSincIntegrand
  rw [intervalIntegral.integral_add]
  · exact (by fun_prop : Continuous fun t : ℝ ↦
      (beta + alpha) * Real.sinc ((beta + alpha) * t)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun t : ℝ ↦
      (beta - alpha) * Real.sinc ((beta - alpha) * t)).intervalIntegrable _ _

theorem integral_symmetricPerronIntegrand_eq_sinc (alpha beta T : ℝ) :
    (∫ t in -T..T, symmetricPerronIntegrand alpha beta t) =
      Complex.ofReal
        ((∫ t in 0..T,
            (beta + alpha) * Real.sinc ((beta + alpha) * t)) +
          ∫ t in 0..T,
            (beta - alpha) * Real.sinc ((beta - alpha) * t)) := by
  have hcontinuous := continuous_symmetricPerronIntegrand alpha beta
  have hneg : IntervalIntegrable (symmetricPerronIntegrand alpha beta)
      volume (-T) 0 := hcontinuous.intervalIntegrable _ _
  have hpos : IntervalIntegrable (symmetricPerronIntegrand alpha beta)
      volume 0 T := hcontinuous.intervalIntegrable _ _
  have hcomp : IntervalIntegrable
      (fun t : ℝ ↦ symmetricPerronIntegrand alpha beta (-t)) volume 0 T :=
    (by fun_prop : Continuous fun t : ℝ ↦
      symmetricPerronIntegrand alpha beta (-t)).intervalIntegrable _ _
  calc
    (∫ t in -T..T, symmetricPerronIntegrand alpha beta t) =
        (∫ t in -T..(0 : ℝ), symmetricPerronIntegrand alpha beta t) +
          ∫ t in (0 : ℝ)..T, symmetricPerronIntegrand alpha beta t :=
      (intervalIntegral.integral_add_adjacent_intervals hneg hpos).symm
    _ = (∫ t in (0 : ℝ)..T, symmetricPerronIntegrand alpha beta (-t)) +
          ∫ t in (0 : ℝ)..T, symmetricPerronIntegrand alpha beta t := by
      rw [intervalIntegral.integral_comp_neg]
      simp
    _ = ∫ t in (0 : ℝ)..T,
          (symmetricPerronIntegrand alpha beta (-t) +
            symmetricPerronIntegrand alpha beta t) := by
      rw [intervalIntegral.integral_add hcomp hpos]
    _ = ∫ t in (0 : ℝ)..T,
          (symmetricPerronIntegrand alpha beta t +
            symmetricPerronIntegrand alpha beta (-t)) := by
      apply intervalIntegral.integral_congr
      intro t _
      exact add_comm _ _
    _ = ∫ t in (0 : ℝ)..T, (pairedSincIntegrand alpha beta t : ℂ) := by
      apply intervalIntegral.integral_congr
      intro t _
      exact symmetricPerronIntegrand_add_neg alpha beta t
    _ = (∫ t in (0 : ℝ)..T, pairedSincIntegrand alpha beta t : ℝ) :=
      intervalIntegral.integral_ofReal
    _ = Complex.ofReal
        ((∫ t in 0..T,
            (beta + alpha) * Real.sinc ((beta + alpha) * t)) +
          ∫ t in 0..T,
            (beta - alpha) * Real.sinc ((beta - alpha) * t)) :=
      congrArg Complex.ofReal
        (integral_pairedSincIntegrand_eq alpha beta T)

theorem inverse_sum_frequency_le_inverse_difference
    {alpha beta T : ℝ} (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hT : 0 < T) (hne : alpha ≠ beta) :
    (T * |beta + alpha|) ^ (-1 : ℤ) ≤
      (T * |alpha - beta|) ^ (-1 : ℤ) := by
  have hsum : 0 < |beta + alpha| :=
    abs_pos.mpr (ne_of_gt (add_pos_of_pos_of_nonneg hbeta halpha))
  have hdiff : 0 < |alpha - beta| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  have habs : |alpha - beta| ≤ |beta + alpha| := by
    calc
      |alpha - beta| ≤ |alpha| + |beta| := abs_sub alpha beta
      _ = alpha + beta := by
        rw [abs_of_nonneg halpha, abs_of_pos hbeta]
      _ = |beta + alpha| := by
        rw [abs_of_pos (add_pos_of_pos_of_nonneg hbeta halpha)]
        ring_nf
  rw [zpow_neg_one, zpow_neg_one]
  exact (inv_le_inv₀ (mul_pos hT hsum) (mul_pos hT hdiff)).2
    (mul_le_mul_of_nonneg_left habs hT.le)

theorem abs_integral_pairedSincIntegrand_sub_step_le
    {alpha beta T : ℝ} (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hT : 0 < T) (hne : alpha ≠ beta) :
    |(∫ t in (0 : ℝ)..T, pairedSincIntegrand alpha beta t) -
        (if alpha < beta then Real.pi else 0)| ≤
      2 * (T * |alpha - beta|) ^ (-1 : ℤ) := by
  have hsum_ne : beta + alpha ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg hbeta halpha)
  have hsum := abs_integral_mul_sinc_sub_sign_pi_div_two_le_inv hT hsum_ne
  have hcompare :=
    inverse_sum_frequency_le_inverse_difference halpha hbeta hT hne
  have hsame :
      (T * |beta - alpha|) ^ (-1 : ℤ) =
        (T * |alpha - beta|) ^ (-1 : ℤ) := by
    rw [abs_sub_comm]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiff_ne : beta - alpha ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hdiff :=
      abs_integral_mul_sinc_sub_sign_pi_div_two_le_inv hT hdiff_ne
    rw [Real.sign_of_pos (add_pos_of_pos_of_nonneg hbeta halpha)] at hsum
    rw [Real.sign_of_pos (sub_pos.mpr hlt)] at hdiff
    rw [if_pos hlt, integral_pairedSincIntegrand_eq]
    calc
      |((∫ t in (0 : ℝ)..T,
            (beta + alpha) * Real.sinc ((beta + alpha) * t)) +
          ∫ t in (0 : ℝ)..T,
            (beta - alpha) * Real.sinc ((beta - alpha) * t)) - Real.pi| =
          |((∫ t in (0 : ℝ)..T,
              (beta + alpha) * Real.sinc ((beta + alpha) * t)) - Real.pi / 2) +
            ((∫ t in (0 : ℝ)..T,
              (beta - alpha) * Real.sinc ((beta - alpha) * t)) - Real.pi / 2)| := by
        ring_nf
      _ ≤ |(∫ t in (0 : ℝ)..T,
              (beta + alpha) * Real.sinc ((beta + alpha) * t)) - Real.pi / 2| +
            |(∫ t in (0 : ℝ)..T,
              (beta - alpha) * Real.sinc ((beta - alpha) * t)) - Real.pi / 2| :=
        abs_add_le _ _
      _ ≤ (T * |beta + alpha|) ^ (-1 : ℤ) +
            (T * |beta - alpha|) ^ (-1 : ℤ) :=
        add_le_add (by simpa only [one_mul] using hsum)
          (by simpa only [one_mul] using hdiff)
      _ ≤ (T * |alpha - beta|) ^ (-1 : ℤ) +
            (T * |alpha - beta|) ^ (-1 : ℤ) :=
        add_le_add hcompare hsame.le
      _ = 2 * (T * |alpha - beta|) ^ (-1 : ℤ) := by
        ring_nf
  · have hdiff_ne : beta - alpha ≠ 0 := sub_ne_zero.mpr hgt.ne
    have hdiff :=
      abs_integral_mul_sinc_sub_sign_pi_div_two_le_inv hT hdiff_ne
    rw [Real.sign_of_pos (add_pos_of_pos_of_nonneg hbeta halpha)] at hsum
    rw [Real.sign_of_neg (sub_neg.mpr hgt)] at hdiff
    rw [if_neg (not_lt_of_ge hgt.le), integral_pairedSincIntegrand_eq,
      sub_zero]
    calc
      |(∫ t in (0 : ℝ)..T,
            (beta + alpha) * Real.sinc ((beta + alpha) * t)) +
          ∫ t in (0 : ℝ)..T,
            (beta - alpha) * Real.sinc ((beta - alpha) * t)| =
          |((∫ t in (0 : ℝ)..T,
              (beta + alpha) * Real.sinc ((beta + alpha) * t)) - Real.pi / 2) +
            ((∫ t in (0 : ℝ)..T,
              (beta - alpha) * Real.sinc ((beta - alpha) * t)) + Real.pi / 2)| := by
        ring_nf
      _ ≤ |(∫ t in (0 : ℝ)..T,
              (beta + alpha) * Real.sinc ((beta + alpha) * t)) - Real.pi / 2| +
            |(∫ t in (0 : ℝ)..T,
              (beta - alpha) * Real.sinc ((beta - alpha) * t)) + Real.pi / 2| :=
        abs_add_le _ _
      _ ≤ (T * |beta + alpha|) ^ (-1 : ℤ) +
            (T * |beta - alpha|) ^ (-1 : ℤ) :=
        add_le_add (by simpa only [one_mul] using hsum)
          (by simpa only [neg_mul, one_mul, sub_neg_eq_add] using hdiff)
      _ ≤ (T * |alpha - beta|) ^ (-1 : ℤ) +
            (T * |alpha - beta|) ^ (-1 : ℤ) :=
        add_le_add hcompare hsame.le
      _ = 2 * (T * |alpha - beta|) ^ (-1 : ℤ) := by
        ring_nf

theorem norm_integral_symmetricPerronIntegrand_sub_step_le
    {alpha beta T : ℝ} (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hT : 0 < T) (hne : alpha ≠ beta) :
    ‖(∫ t in -T..T, symmetricPerronIntegrand alpha beta t) -
      (if alpha < beta then (Real.pi : ℂ) else 0)‖ ≤
      2 / (T * |alpha - beta|) := by
  rw [integral_symmetricPerronIntegrand_eq_sinc]
  rw [← integral_pairedSincIntegrand_eq]
  have hstep : (if alpha < beta then (Real.pi : ℂ) else 0) =
      ((if alpha < beta then Real.pi else 0 : ℝ) : ℂ) := by
    by_cases h : alpha < beta <;> simp [h]
  rw [hstep, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simpa [
    div_eq_mul_inv, zpow_neg_one] using
    abs_integral_pairedSincIntegrand_sub_step_le halpha hbeta hT hne

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff
open scoped Interval

theorem log_four_div_three_div_le_abs_log_natCast_div_natCast_add_half
    {r k : ℕ} {L : ℝ} (hr : 0 < r) (hk : 0 < k) (hL : 0 < L)
    (hrL : (r : ℝ) ≤ L) (hkL : (k : ℝ) ≤ L) :
    Real.log (4 / 3 : ℝ) / L ≤
      |Real.log ((r : ℝ) / ((k : ℝ) + 1 / 2))| := by
  let y : ℝ := (k : ℝ) + 1 / 2
  have hrR : 0 < (r : ℝ) := by positivity
  have hy : 0 < y := by
    dsimp [y]
    positivity
  have hrone : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hLone : (1 : ℝ) ≤ L := hrone.trans hrL
  have hlog_le : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    norm_num at h ⊢
    exact h
  have hbase : Real.log (4 / 3 : ℝ) / L ≤ 1 / (2 * L + 1) := by
    calc
      Real.log (4 / 3 : ℝ) / L ≤ (1 / 3 : ℝ) / L :=
        div_le_div_of_nonneg_right hlog_le hL.le
      _ = 1 / (3 * L) := by
        field_simp [hL.ne']
      _ ≤ 1 / (2 * L + 1) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
  apply hbase.trans
  by_cases hrk : r ≤ k
  · have hrkR : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
    have hry : (r : ℝ) < y := by
      dsimp [y]
      nlinarith
    have hloglt : Real.log (r : ℝ) < Real.log y :=
      Real.log_lt_log hrR hry
    have hratio : 0 < y / (r : ℝ) := div_pos hy hrR
    have hloglower := Real.one_sub_inv_le_log_of_pos hratio
    rw [Real.log_div hy.ne' hrR.ne'] at hloglower
    have hgap : (1 / 2 : ℝ) ≤ y - (r : ℝ) := by
      dsimp [y]
      nlinarith
    have hyL : y ≤ L + 1 / 2 := by
      dsimp [y]
      nlinarith
    have hone : 1 / (2 * L + 1) ≤ (1 / 2 : ℝ) / y := by
      rw [div_le_div_iff₀ (by positivity) hy]
      nlinarith
    have hinv : 1 - (y / (r : ℝ))⁻¹ = (y - (r : ℝ)) / y := by
      field_simp [hy.ne', hrR.ne']
    rw [hinv] at hloglower
    have hhalf : (1 / 2 : ℝ) / y ≤ (y - (r : ℝ)) / y :=
      div_le_div_of_nonneg_right hgap hy.le
    rw [Real.log_div hrR.ne' hy.ne', abs_of_neg (sub_neg.mpr hloglt)]
    simpa only [neg_sub] using hone.trans (hhalf.trans hloglower)
  · have hkr : k < r := lt_of_not_ge hrk
    have hk1r : k + 1 ≤ r := Nat.succ_le_iff.mpr hkr
    have hk1rR : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk1r
    have hyr : y < (r : ℝ) := by
      dsimp [y]
      norm_num at hk1rR ⊢
      nlinarith
    have hloglt : Real.log y < Real.log (r : ℝ) :=
      Real.log_lt_log hy hyr
    have hratio : 0 < (r : ℝ) / y := div_pos hrR hy
    have hloglower := Real.one_sub_inv_le_log_of_pos hratio
    rw [Real.log_div hrR.ne' hy.ne'] at hloglower
    have hgap : (1 / 2 : ℝ) ≤ (r : ℝ) - y := by
      dsimp [y]
      norm_num at hk1rR ⊢
      nlinarith
    have hone : 1 / (2 * L + 1) ≤ (1 / 2 : ℝ) / (r : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hrR]
      nlinarith
    have hinv : 1 - ((r : ℝ) / y)⁻¹ = ((r : ℝ) - y) / (r : ℝ) := by
      field_simp [hy.ne', hrR.ne']
    rw [hinv] at hloglower
    have hhalf : (1 / 2 : ℝ) / (r : ℝ) ≤
        ((r : ℝ) - y) / (r : ℝ) :=
      div_le_div_of_nonneg_right hgap hrR.le
    rw [Real.log_div hrR.ne' hy.ne', abs_of_pos (sub_pos.mpr hloglt)]
    exact hone.trans (hhalf.trans hloglower)

theorem log_natCast_add_half_le_log_two_mul
    {k : ℕ} {L : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hkL : (k : ℝ) ≤ L) :
    Real.log ((k : ℝ) + 1 / 2) ≤ Real.log (2 * L) := by
  have hkone : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hLone : (1 : ℝ) ≤ L := hkone.trans hkL
  apply Real.log_le_log (by positivity)
  nlinarith

theorem norm_integral_log_natCast_halfIntegerPerron_sub_step_le_exact
    {r k : ℕ} {T : ℝ} (hr : 0 < r) (hk : 0 < k) (hT : 0 < T) :
    ‖(∫ t in -T..T,
        symmetricPerronIntegrand (Real.log (r : ℝ))
          (Real.log ((k : ℝ) + 1 / 2)) t) -
      (if r ≤ k then (Real.pi : ℂ) else 0)‖ ≤
      2 / (T * |Real.log ((r : ℝ) / ((k : ℝ) + 1 / 2))|) := by
  let y : ℝ := (k : ℝ) + 1 / 2
  have hrR : 0 < (r : ℝ) := by positivity
  have hy : 0 < y := by
    dsimp [y]
    positivity
  have hkone : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hyone : 1 < y := by
    dsimp [y]
    nlinarith
  have halpha : 0 ≤ Real.log (r : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hr
  have hbeta : 0 < Real.log y := Real.log_pos hyone
  have hcutoff : (r : ℝ) < y ↔ r ≤ k := by
    constructor
    · intro hry
      by_contra hrk
      have hk1r : k + 1 ≤ r := Nat.succ_le_iff.mpr (lt_of_not_ge hrk)
      have hk1rR : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk1r
      dsimp [y] at hry
      norm_num at hk1rR
      nlinarith
    · intro hrk
      have hrkR : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
      dsimp [y]
      nlinarith
  have hlogcutoff : Real.log (r : ℝ) < Real.log y ↔ r ≤ k :=
    (Real.log_lt_log_iff hrR hy).trans hcutoff
  have hry_ne : (r : ℝ) ≠ y := by
    by_cases hrk : r ≤ k
    · exact ne_of_lt (hcutoff.mpr hrk)
    · have hk1r : k + 1 ≤ r := Nat.succ_le_iff.mpr (lt_of_not_ge hrk)
      have hk1rR : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk1r
      dsimp [y]
      norm_num at hk1rR ⊢
      nlinarith
  have hlog_ne : Real.log (r : ℝ) ≠ Real.log y := by
    intro h
    apply hry_ne
    exact Real.log_injOn_pos (Set.mem_Ioi.2 hrR) (Set.mem_Ioi.2 hy) h
  have hkernel := norm_integral_symmetricPerronIntegrand_sub_step_le
    halpha hbeta hT hlog_ne
  rw [← Real.log_div hrR.ne' hy.ne'] at hkernel
  dsimp [y] at hlogcutoff hkernel ⊢
  simpa only [hlogcutoff] using hkernel

theorem norm_integral_log_natCast_halfIntegerPerron_sub_step_le
    {r k : ℕ} {L T : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hL : 0 < L)
    (hrL : (r : ℝ) ≤ L) (hkL : (k : ℝ) ≤ L) (hT : 0 < T) :
    ‖(∫ t in -T..T,
        symmetricPerronIntegrand (Real.log (r : ℝ))
          (Real.log ((k : ℝ) + 1 / 2)) t) -
      (if r ≤ k then (Real.pi : ℂ) else 0)‖ ≤
      2 * L / (T * Real.log (4 / 3 : ℝ)) := by
  have hexact :=
    norm_integral_log_natCast_halfIntegerPerron_sub_step_le_exact hr hk hT
  have hsep := log_four_div_three_div_le_abs_log_natCast_div_natCast_add_half
    hr hk hL hrL hkL
  have hlog : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hsmall : 0 < Real.log (4 / 3 : ℝ) / L := div_pos hlog hL
  calc
    ‖(∫ t in -T..T,
        symmetricPerronIntegrand (Real.log (r : ℝ))
          (Real.log ((k : ℝ) + 1 / 2)) t) -
      (if r ≤ k then (Real.pi : ℂ) else 0)‖ ≤
        2 / (T * |Real.log ((r : ℝ) / ((k : ℝ) + 1 / 2))|) := hexact
    _ ≤ 2 / (T * (Real.log (4 / 3 : ℝ) / L)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hT hsmall)
        (mul_le_mul_of_nonneg_left hsep hT.le)
    _ = 2 * L / (T * Real.log (4 / 3 : ℝ)) := by
      field_simp [hT.ne', hlog.ne', hL.ne']

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff

noncomputable def perronEnvelope (B t : ℝ) : ℝ :=
  if B = 0 then 0 else (max |t| B⁻¹)⁻¹

theorem perronEnvelope_zero {B : ℝ} (hB : 0 ≤ B) :
    perronEnvelope B 0 = B := by
  by_cases hB0 : B = 0
  · simp [perronEnvelope, hB0]
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    rw [perronEnvelope, if_neg hB0, abs_zero,
      max_eq_right (inv_nonneg.mpr hBpos.le), inv_inv]

theorem perronEnvelope_of_ne {B t : ℝ} (hB : 0 ≤ B) (ht : t ≠ 0) :
    perronEnvelope B t = min |t|⁻¹ B := by
  by_cases hB0 : B = 0
  · simp [perronEnvelope, hB0, inv_nonneg]
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  rw [perronEnvelope, if_neg hB0]
  rcases le_total |t| B⁻¹ with h | h
  · rw [max_eq_right h, inv_inv, min_eq_right]
    exact (le_inv_comm₀ hBpos (abs_pos.mpr ht)).2 h
  · rw [max_eq_left h, min_eq_left]
    exact (inv_le_comm₀ (abs_pos.mpr ht) hBpos).2 h

theorem continuous_perronEnvelope {B : ℝ} (hB : 0 ≤ B) :
    Continuous (perronEnvelope B) := by
  by_cases hB0 : B = 0
  · subst B
    unfold perronEnvelope
    simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  change Continuous (fun t => if B = 0 then 0 else (max |t| B⁻¹)⁻¹)
  simp only [if_neg hB0]
  apply Continuous.inv₀ (continuous_abs.max continuous_const)
  intro t
  exact ne_of_gt ((inv_pos.mpr hBpos).trans_le (le_max_right _ _))

theorem abs_mul_sinc_le_self (beta t : ℝ) (hbeta : 0 ≤ beta) :
    |beta * Real.sinc (beta * t)| ≤ beta := by
  rw [abs_mul, abs_of_nonneg hbeta]
  exact mul_le_of_le_one_right hbeta (Real.abs_sinc_le_one _)

theorem abs_mul_sinc_le_inv (beta t : ℝ) (ht : t ≠ 0) :
    |beta * Real.sinc (beta * t)| ≤ |t|⁻¹ := by
  by_cases hb : beta = 0
  · simp [hb, abs_nonneg]
  rw [Real.sinc_of_ne_zero (mul_ne_zero hb ht)]
  have hrewrite : beta * (Real.sin (beta * t) / (beta * t)) =
      Real.sin (beta * t) / t := by
    field_simp
  rw [hrewrite, abs_div, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg t))
    (Real.abs_sin_le_one _)

theorem abs_mul_sinc_le_perronEnvelope
    {beta B : ℝ} (hbeta : 0 ≤ beta) (hbetaB : beta ≤ B) (t : ℝ) :
    |beta * Real.sinc (beta * t)| ≤ perronEnvelope B t := by
  have hB : 0 ≤ B := hbeta.trans hbetaB
  by_cases ht : t = 0
  · subst t
    rw [perronEnvelope_zero hB]
    simpa [abs_of_nonneg hbeta] using hbetaB
  rw [perronEnvelope_of_ne hB ht]
  exact le_min (abs_mul_sinc_le_inv beta t ht)
    ((abs_mul_sinc_le_self beta t hbeta).trans hbetaB)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff
open scoped Interval

theorem norm_integral_finset_halfIntegerPerron_sub_steps_le
    {ι : Type*} (s : Finset ι) (r : ι → ℕ) (c : ι → ℂ)
    {k : ℕ} {L T : ℝ}
    (hr : ∀ i ∈ s, 0 < r i) (hk : 0 < k) (hL : 0 < L)
    (hrL : ∀ i ∈ s, (r i : ℝ) ≤ L) (hkL : (k : ℝ) ≤ L)
    (hT : 0 < T) :
    ‖(∫ t in -T..T, ∑ i ∈ s,
        c i * symmetricPerronIntegrand (Real.log (r i : ℝ))
          (Real.log ((k : ℝ) + 1 / 2)) t) -
      ∑ i ∈ s, c i * (if r i ≤ k then (Real.pi : ℂ) else 0)‖ ≤
      (2 * L / (T * Real.log (4 / 3 : ℝ))) *
        ∑ i ∈ s, ‖c i‖ := by
  have hint (i : ι) (hi : i ∈ s) :
      IntervalIntegrable
        (fun t : ℝ => c i *
          symmetricPerronIntegrand (Real.log (r i : ℝ))
            (Real.log ((k : ℝ) + 1 / 2)) t) volume (-T) T := by
    apply Continuous.intervalIntegrable
    unfold symmetricPerronIntegrand
    fun_prop
  rw [intervalIntegral.integral_finsetSum hint]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ i ∈ s,
        (c i * (∫ t in -T..T,
          symmetricPerronIntegrand (Real.log (r i : ℝ))
            (Real.log ((k : ℝ) + 1 / 2)) t) -
          c i * (if r i ≤ k then (Real.pi : ℂ) else 0))‖ ≤
        ∑ i ∈ s,
          ‖c i‖ * (2 * L / (T * Real.log (4 / 3 : ℝ))) := by
      apply norm_sum_le_of_le
      intro i hi
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_integral_log_natCast_halfIntegerPerron_sub_step_le
          (hr i hi) hk hL (hrL i hi) hkL hT)
        (norm_nonneg _)
    _ = (2 * L / (T * Real.log (4 / 3 : ℝ))) *
        ∑ i ∈ s, ‖c i‖ := by
      rw [← Finset.sum_mul]
      ring

noncomputable def natLogTwist (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ))

theorem natLogTwist_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : ℝ) :
    natLogTwist (m * n) t = natLogTwist m t * natLogTwist n t := by
  unfold natLogTwist
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), mul_add]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem norm_natLogTwist (n : ℕ) (t : ℝ) :
    ‖natLogTwist n t‖ = 1 := by
  unfold natLogTwist
  have hphase : -Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ) =
      ((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hphase, Complex.norm_exp_ofReal_mul_I]

theorem norm_integral_bilinearPerron_sub_cutoff_le
    (q : ℕ) (χ : DirichletCharacter ℂ q)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ)
    {k : ℕ} {L T : ℝ}
    (hk : 0 < k) (hL : 0 < L) (hkL : (k : ℝ) ≤ L) (hT : 0 < T)
    (hmPos : ∀ m ∈ sm, 0 < m)
    (hnPos : ∀ n ∈ sn, 0 < n)
    (hprod : ∀ m ∈ sm, ∀ n ∈ sn, ((m * n : ℕ) : ℝ) ≤ L) :
    ‖(∫ t in -T..T,
        ((Real.log ((k : ℝ) + 1 / 2) *
          Real.sinc (Real.log ((k : ℝ) + 1 / 2) * t) : ℝ) : ℂ) *
          (∑ m ∈ sm, ∑ n ∈ sn,
            (a m * natLogTwist m t) * (b n * natLogTwist n t) * χ (m * n))) -
      (Real.pi : ℂ) *
        (∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
          a m * b n * χ (m * n))‖ ≤
      2 * L / (T * Real.log (4 / 3 : ℝ)) *
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
  classical
  let s := sm ×ˢ sn
  let r : ℕ × ℕ → ℕ := fun x => x.1 * x.2
  let c : ℕ × ℕ → ℂ := fun x => a x.1 * b x.2 * χ (x.1 * x.2)
  have hr : ∀ x ∈ s, 0 < r x := by
    intro x hx
    rw [Finset.mem_product] at hx
    exact Nat.mul_pos (hmPos x.1 hx.1) (hnPos x.2 hx.2)
  have hrL : ∀ x ∈ s, (r x : ℝ) ≤ L := by
    intro x hx
    rw [Finset.mem_product] at hx
    exact hprod x.1 hx.1 x.2 hx.2
  have hagg := norm_integral_finset_halfIntegerPerron_sub_steps_le
    s r c hr hk hL hrL hkL hT
  have hintegrand (t : ℝ) :
      (∑ x ∈ s, c x *
        symmetricPerronIntegrand (Real.log (r x : ℝ))
          (Real.log ((k : ℝ) + 1 / 2)) t) =
        ((Real.log ((k : ℝ) + 1 / 2) *
          Real.sinc (Real.log ((k : ℝ) + 1 / 2) * t) : ℝ) : ℂ) *
          (∑ m ∈ sm, ∑ n ∈ sn,
            (a m * natLogTwist m t) * (b n * natLogTwist n t) * χ (m * n)) := by
    rw [Finset.sum_product]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hmm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hnn
    simp only [c, r, symmetricPerronIntegrand]
    change (a m * b n * χ (m * n)) *
        (natLogTwist (m * n) t *
          ((Real.log ((k : ℝ) + 1 / 2) *
            Real.sinc (Real.log ((k : ℝ) + 1 / 2) * t) : ℝ) : ℂ)) = _
    rw [natLogTwist_mul (hmPos m hmm) (hnPos n hnn)]
    ring
  have hcutoff :
      (∑ x ∈ s, c x * (if r x ≤ k then (Real.pi : ℂ) else 0)) =
        (Real.pi : ℂ) *
          (∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
            a m * b n * χ (m * n)) := by
    rw [Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _hmm
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _hnn
    by_cases hmn : m * n ≤ k <;> simp [r, c, hmn]
    ring
  have hcoeff :
      (∑ x ∈ s, ‖c x‖) ≤
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
    apply Finset.sum_le_sum
    intro m _hmm
    apply Finset.sum_le_sum
    intro n _hnn
    simp only [c, norm_mul]
    calc
      ‖a m‖ * ‖b n‖ * ‖χ (m * n)‖ ≤ ‖a m‖ * ‖b n‖ * 1 :=
        mul_le_mul_of_nonneg_left (χ.norm_le_one _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖a m‖ * ‖b n‖ := mul_one _
  have herror : 0 ≤ 2 * L / (T * Real.log (4 / 3 : ℝ)) := by positivity
  rw [intervalIntegral.integral_congr (fun t _ => hintegrand t), hcutoff] at hagg
  calc
    ‖(∫ t in -T..T,
        ((Real.log ((k : ℝ) + 1 / 2) *
          Real.sinc (Real.log ((k : ℝ) + 1 / 2) * t) : ℝ) : ℂ) *
          (∑ m ∈ sm, ∑ n ∈ sn,
            (a m * natLogTwist m t) * (b n * natLogTwist n t) * χ (m * n))) -
      (Real.pi : ℂ) *
        (∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
          a m * b n * χ (m * n))‖ ≤
        2 * L / (T * Real.log (4 / 3 : ℝ)) * ∑ x ∈ s, ‖c x‖ := hagg
    _ ≤ 2 * L / (T * Real.log (4 / 3 : ℝ)) *
        ((∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖)) :=
      mul_le_mul_of_nonneg_left hcoeff herror
    _ = 2 * L / (T * Real.log (4 / 3 : ℝ)) *
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by ring

theorem pi_mul_norm_bilinearCutoff_le_integral_perronEnvelope_add
    (q : ℕ) (χ : DirichletCharacter ℂ q)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ)
    {k : ℕ} {L T : ℝ}
    (hk : 0 < k) (hL : 0 < L) (hkL : (k : ℝ) ≤ L) (hT : 0 < T)
    (hmPos : ∀ m ∈ sm, 0 < m)
    (hnPos : ∀ n ∈ sn, 0 < n)
    (hprod : ∀ m ∈ sm, ∀ n ∈ sn, ((m * n : ℕ) : ℝ) ≤ L) :
    Real.pi *
        ‖∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
          a m * b n * χ (m * n)‖ ≤
      (∫ t in -T..T,
        perronEnvelope (Real.log (2 * L)) t *
          ‖∑ m ∈ sm, ∑ n ∈ sn,
            (a m * natLogTwist m t) * (b n * natLogTwist n t) * χ (m * n)‖) +
      2 * L / (T * Real.log (4 / 3 : ℝ)) *
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
  classical
  let beta : ℝ := Real.log ((k : ℝ) + 1 / 2)
  let B : ℝ := Real.log (2 * L)
  let rect : ℝ → ℂ := fun t =>
    ∑ m ∈ sm, ∑ n ∈ sn,
      (a m * natLogTwist m t) * (b n * natLogTwist n t) * χ (m * n)
  let cutoff : ℂ :=
    ∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
      a m * b n * χ (m * n)
  let error : ℝ := 2 * L / (T * Real.log (4 / 3 : ℝ)) *
    (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖)
  have hbeta : 0 < beta := by
    apply Real.log_pos
    have hkone : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hbetaB : beta ≤ B :=
    log_natCast_add_half_le_log_two_mul hk hL hkL
  have hB : 0 ≤ B := hbeta.le.trans hbetaB
  have hraw :
      ‖(∫ t in -T..T,
          ((beta * Real.sinc (beta * t) : ℝ) : ℂ) * rect t) -
        (Real.pi : ℂ) * cutoff‖ ≤ error := by
    simpa only [beta, rect, cutoff, error] using
      norm_integral_bilinearPerron_sub_cutoff_le
        q χ sm sn a b hk hL hkL hT hmPos hnPos hprod
  have hrect : Continuous rect := by
    dsimp only [rect, natLogTwist]
    fun_prop
  have hbound : IntervalIntegrable
      (fun t => perronEnvelope B t * ‖rect t‖) volume (-T) T :=
    ((continuous_perronEnvelope hB).mul hrect.norm).intervalIntegrable _ _
  have hintegral :
      ‖∫ t in -T..T,
        ((beta * Real.sinc (beta * t) : ℝ) : ℂ) * rect t‖ ≤
        ∫ t in -T..T, perronEnvelope B t * ‖rect t‖ := by
    apply intervalIntegral.norm_integral_le_of_norm_le (by linarith) _ hbound
    filter_upwards with t ht
    have hkernel := abs_mul_sinc_le_perronEnvelope hbeta.le hbetaB t
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_right hkernel (norm_nonneg (rect t))
  let I : ℂ := ∫ t in -T..T,
    ((beta * Real.sinc (beta * t) : ℝ) : ℂ) * rect t
  have htriangle : ‖(Real.pi : ℂ) * cutoff‖ ≤
      ‖I‖ + ‖I - (Real.pi : ℂ) * cutoff‖ := by
    simpa only [sub_sub_cancel] using
      norm_sub_le I (I - (Real.pi : ℂ) * cutoff)
  calc
    Real.pi * ‖∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
        a m * b n * χ (m * n)‖ = ‖(Real.pi : ℂ) * cutoff‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    _ ≤ ‖I‖ + ‖I - (Real.pi : ℂ) * cutoff‖ := htriangle
    _ ≤ (∫ t in -T..T, perronEnvelope B t * ‖rect t‖) + error :=
      add_le_add (by simpa only [I] using hintegral)
        (by simpa only [I] using hraw)
    _ = (∫ t in -T..T,
        perronEnvelope (Real.log (2 * L)) t *
          ‖∑ m ∈ sm, ∑ n ∈ sn,
            (a m * natLogTwist m t) * (b n * natLogTwist n t) * χ (m * n)‖) +
        2 * L / (T * Real.log (4 / 3 : ℝ)) *
          (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
      rfl

noncomputable def bilinearProductCutoffSum
    (k q : ℕ) (χ : DirichletCharacter ℂ q)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
    a m * b n * χ (m * n)

noncomputable def bilinearProductCutoffMaximum
    (K q : ℕ) (χ : DirichletCharacter ℂ q)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ) : ℝ :=
  if hK : 1 ≤ K then
    (Finset.Icc 1 K).sup' (Finset.nonempty_Icc.mpr hK)
      (fun k => ‖bilinearProductCutoffSum k q χ sm sn a b‖)
  else 0

theorem norm_bilinearProductCutoffSum_le_maximum
    (K q : ℕ) (χ : DirichletCharacter ℂ q)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 K) :
    ‖bilinearProductCutoffSum k q χ sm sn a b‖ ≤
      bilinearProductCutoffMaximum K q χ sm sn a b := by
  have hK : 1 ≤ K := (Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hk).2
  rw [bilinearProductCutoffMaximum, dif_pos hK]
  exact Finset.le_sup'
    (fun j => ‖bilinearProductCutoffSum j q χ sm sn a b‖) hk

theorem pi_mul_bilinearProductCutoffMaximum_le_integral_perronEnvelope_add
    {K q : ℕ} (hK : 0 < K) (χ : DirichletCharacter ℂ q)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
    (hmPos : ∀ m ∈ sm, 0 < m)
    (hnPos : ∀ n ∈ sn, 0 < n)
    (hprod : ∀ m ∈ sm, ∀ n ∈ sn, m * n ≤ K) :
    Real.pi * bilinearProductCutoffMaximum K q χ sm sn a b ≤
      (∫ t in -T..T,
        perronEnvelope (Real.log (2 * (K : ℝ))) t *
          ‖∑ m ∈ sm, ∑ n ∈ sn,
            (a m * natLogTwist m t) * (b n * natLogTwist n t) *
              χ (m * n)‖) +
      2 * (K : ℝ) / (T * Real.log (4 / 3 : ℝ)) *
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
  let s := Finset.Icc 1 K
  let f : ℕ → ℝ := fun k => ‖bilinearProductCutoffSum k q χ sm sn a b‖
  have hKone : 1 ≤ K := hK
  have hs : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hKone⟩⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' hs f
  have hkBounds := Finset.mem_Icc.mp hk
  have hkKReal : (k : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast hkBounds.2
  have hprodReal :
      ∀ m ∈ sm, ∀ n ∈ sn, ((m * n : ℕ) : ℝ) ≤ (K : ℝ) := by
    intro m hm n hn
    exact_mod_cast hprod m hm n hn
  have hfixed :=
    pi_mul_norm_bilinearCutoff_le_integral_perronEnvelope_add
      q χ sm sn a b hkBounds.1 (by positivity) hkKReal hT
        hmPos hnPos hprodReal
  rw [bilinearProductCutoffMaximum, dif_pos hKone]
  change Real.pi * s.sup' hs f ≤ _
  rw [hmax]
  simpa only [f, bilinearProductCutoffSum] using hfixed

theorem sum_weighted_card_primitiveCharacters_le_sq (Q : ℕ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        (Fintype.card (primitiveCharacters q) : ℝ)) ≤ (Q : ℝ) ^ 2 := by
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          (Fintype.card (primitiveCharacters q) : ℝ)) ≤
        ∑ q ∈ Finset.Ioc 0 Q, (q : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqpos : 0 < q := (Finset.mem_Ioc.mp hq).1
      have hphi : 0 < (q.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hqpos
      calc
        (q : ℝ) / (q.totient : ℝ) *
            (Fintype.card (primitiveCharacters q) : ℝ) ≤
            (q : ℝ) / (q.totient : ℝ) * (q.totient : ℝ) := by
          gcongr
          exact_mod_cast card_primitiveCharacters_le_totient hqpos
        _ = (q : ℝ) := by field_simp
    _ ≤ ∑ _q ∈ Finset.Ioc 0 Q, (Q : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      exact_mod_cast (Finset.mem_Ioc.mp hq).2
    _ = (Q : ℝ) ^ 2 := by
      simp [Nat.card_Ioc]
      ring

theorem pi_mul_sum_weighted_bilinearProductCutoffMaximum_le
    {K : ℕ} (hK : 0 < K) (Q : ℕ)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
    (hmPos : ∀ m ∈ sm, 0 < m)
    (hnPos : ∀ n ∈ sn, 0 < n)
    (hprod : ∀ m ∈ sm, ∀ n ∈ sn, m * n ≤ K) :
    Real.pi *
        (∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ ψ : primitiveCharacters q,
              bilinearProductCutoffMaximum K q ψ.1 sm sn a b) ≤
      (∫ t in -T..T,
        perronEnvelope (Real.log (2 * (K : ℝ))) t *
          ∑ q ∈ Finset.Ioc 0 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ ψ : primitiveCharacters q,
                ‖∑ m ∈ sm, ∑ n ∈ sn,
                  (a m * natLogTwist m t) *
                    (b n * natLogTwist n t) * ψ.1 (m * n)‖) +
      (2 * (K : ℝ) / (T * Real.log (4 / 3 : ℝ)) *
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖)) * (Q : ℝ) ^ 2 := by
  let weight : ℕ → ℝ := fun q => (q : ℝ) / (q.totient : ℝ)
  let rect : (q : ℕ) → primitiveCharacters q → ℝ → ℂ :=
    fun _q ψ t => ∑ m ∈ sm, ∑ n ∈ sn,
      (a m * natLogTwist m t) * (b n * natLogTwist n t) * ψ.1 (m * n)
  let envelope : ℝ → ℝ := perronEnvelope (Real.log (2 * (K : ℝ)))
  let f : (q : ℕ) → primitiveCharacters q → ℝ → ℝ :=
    fun q ψ t => envelope t * ‖rect q ψ t‖
  let error : ℝ := 2 * (K : ℝ) / (T * Real.log (4 / 3 : ℝ)) *
    (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖)
  have hB : 0 ≤ Real.log (2 * (K : ℝ)) := by
    apply Real.log_nonneg
    have hKone : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    nlinarith
  have hrect (q : ℕ) (ψ : primitiveCharacters q) :
      Continuous (rect q ψ) := by
    dsimp only [rect, natLogTwist]
    fun_prop
  have hf (q : ℕ) (ψ : primitiveCharacters q) : Continuous (f q ψ) :=
    (continuous_perronEnvelope hB).mul (hrect q ψ).norm
  have hweight {q : ℕ} (hq : q ∈ Finset.Ioc 0 Q) : 0 ≤ weight q := by
    have hqpos : 0 < q := (Finset.mem_Ioc.mp hq).1
    have hphi : 0 < (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hqpos
    exact div_nonneg (Nat.cast_nonneg q) hphi.le
  have hfixed (q : ℕ) (_hq : q ∈ Finset.Ioc 0 Q)
      (ψ : primitiveCharacters q) :
      Real.pi * bilinearProductCutoffMaximum K q ψ.1 sm sn a b ≤
        (∫ t in -T..T, f q ψ t) + error := by
    simpa only [f, envelope, rect, error] using
      pi_mul_bilinearProductCutoffMaximum_le_integral_perronEnvelope_add
        hK ψ.1 sm sn a b hT hmPos hnPos hprod
  have hsum :
      (∑ q ∈ Finset.Ioc 0 Q, weight q *
        ∑ ψ : primitiveCharacters q,
          Real.pi * bilinearProductCutoffMaximum K q ψ.1 sm sn a b) ≤
      ∑ q ∈ Finset.Ioc 0 Q, weight q *
        ∑ ψ : primitiveCharacters q,
          ((∫ t in -T..T, f q ψ t) + error) := by
    apply Finset.sum_le_sum
    intro q hq
    apply mul_le_mul_of_nonneg_left _ (hweight hq)
    apply Finset.sum_le_sum
    intro ψ _hψ
    exact hfixed q hq ψ
  have hinterchange :
      (∑ q ∈ Finset.Ioc 0 Q, weight q *
        ∑ ψ : primitiveCharacters q, ∫ t in -T..T, f q ψ t) =
      ∫ t in -T..T,
        ∑ q ∈ Finset.Ioc 0 Q, weight q *
          ∑ ψ : primitiveCharacters q, f q ψ t := by
    symm
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro q _hq
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum]
      intro ψ _hψ
      exact (hf q ψ).intervalIntegrable _ _
    · intro q _hq
      have hsumContinuous : Continuous (fun t =>
          ∑ ψ : primitiveCharacters q, f q ψ t) :=
        continuous_finsetSum Finset.univ (fun ψ _hψ => hf q ψ)
      exact (continuous_const.mul hsumContinuous).intervalIntegrable _ _
  have hmass :
      (∑ q ∈ Finset.Ioc 0 Q, weight q *
        (Fintype.card (primitiveCharacters q) : ℝ)) ≤ (Q : ℝ) ^ 2 := by
    simpa only [weight] using sum_weighted_card_primitiveCharacters_le_sq Q
  have herror : 0 ≤ error := by
    dsimp only [error]
    positivity
  calc
    Real.pi *
        (∑ q ∈ Finset.Ioc 0 Q, weight q *
          ∑ ψ : primitiveCharacters q,
            bilinearProductCutoffMaximum K q ψ.1 sm sn a b) =
        ∑ q ∈ Finset.Ioc 0 Q, weight q *
          ∑ ψ : primitiveCharacters q,
            Real.pi * bilinearProductCutoffMaximum K q ψ.1 sm sn a b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _hq
      calc
        Real.pi * (weight q *
            ∑ ψ : primitiveCharacters q,
              bilinearProductCutoffMaximum K q ψ.1 sm sn a b) =
            weight q * (Real.pi *
              ∑ ψ : primitiveCharacters q,
                bilinearProductCutoffMaximum K q ψ.1 sm sn a b) := by
          ring
        _ = weight q *
            ∑ ψ : primitiveCharacters q,
              Real.pi * bilinearProductCutoffMaximum K q ψ.1 sm sn a b := by
          rw [Finset.mul_sum]
    _ ≤ ∑ q ∈ Finset.Ioc 0 Q, weight q *
          ∑ ψ : primitiveCharacters q,
            ((∫ t in -T..T, f q ψ t) + error) := hsum
    _ = (∑ q ∈ Finset.Ioc 0 Q, weight q *
          ∑ ψ : primitiveCharacters q, ∫ t in -T..T, f q ψ t) +
        error * (∑ q ∈ Finset.Ioc 0 Q, weight q *
          (Fintype.card (primitiveCharacters q) : ℝ)) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, mul_add]
      rw [Finset.sum_add_distrib]
      congr 1
      calc
        (∑ q ∈ Finset.Ioc 0 Q,
            weight q * ((Fintype.card (primitiveCharacters q) : ℝ) * error)) =
            ∑ q ∈ Finset.Ioc 0 Q,
              (weight q * (Fintype.card (primitiveCharacters q) : ℝ)) * error := by
          apply Finset.sum_congr rfl
          intro q _hq
          ring
        _ = (∑ q ∈ Finset.Ioc 0 Q,
              weight q * (Fintype.card (primitiveCharacters q) : ℝ)) * error := by
          rw [Finset.sum_mul]
        _ = error * (∑ q ∈ Finset.Ioc 0 Q,
              weight q * (Fintype.card (primitiveCharacters q) : ℝ)) := by ring
    _ = (∫ t in -T..T,
          ∑ q ∈ Finset.Ioc 0 Q, weight q *
            ∑ ψ : primitiveCharacters q, f q ψ t) +
        error * (∑ q ∈ Finset.Ioc 0 Q, weight q *
          (Fintype.card (primitiveCharacters q) : ℝ)) := by
      rw [hinterchange]
    _ ≤ (∫ t in -T..T,
          ∑ q ∈ Finset.Ioc 0 Q, weight q *
            ∑ ψ : primitiveCharacters q, f q ψ t) +
        error * (Q : ℝ) ^ 2 := by gcongr
    _ = _ := by
      dsimp only [weight, error]
      congr 1
      apply intervalIntegral.integral_congr
      intro t _ht
      dsimp only [f, envelope, rect]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _hq
      apply Finset.sum_congr rfl
      intro ψ _hψ
      ring

theorem sum_weighted_bilinearProductCutoffMaximum_le
    {K : ℕ} (hK : 0 < K) (Q : ℕ)
    (sm sn : Finset ℕ) (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
    (hmPos : ∀ m ∈ sm, 0 < m)
    (hnPos : ∀ n ∈ sn, 0 < n)
    (hprod : ∀ m ∈ sm, ∀ n ∈ sn, m * n ≤ K) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ ψ : primitiveCharacters q,
          bilinearProductCutoffMaximum K q ψ.1 sm sn a b) ≤
      1 / Real.pi *
        (∫ t in -T..T,
          perronEnvelope (Real.log (2 * (K : ℝ))) t *
            ∑ q ∈ Finset.Ioc 0 Q,
              (q : ℝ) / (q.totient : ℝ) *
                ∑ ψ : primitiveCharacters q,
                  ‖∑ m ∈ sm, ∑ n ∈ sn,
                    (a m * natLogTwist m t) *
                      (b n * natLogTwist n t) * ψ.1 (m * n)‖) +
      2 * (K : ℝ) * (Q : ℝ) ^ 2 /
          (Real.pi * Real.log (4 / 3 : ℝ) * T) *
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
  let S : ℝ := ∑ q ∈ Finset.Ioc 0 Q,
    (q : ℝ) / (q.totient : ℝ) *
      ∑ ψ : primitiveCharacters q,
        bilinearProductCutoffMaximum K q ψ.1 sm sn a b
  let I : ℝ := ∫ t in -T..T,
    perronEnvelope (Real.log (2 * (K : ℝ))) t *
      ∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ ψ : primitiveCharacters q,
            ‖∑ m ∈ sm, ∑ n ∈ sn,
              (a m * natLogTwist m t) *
                (b n * natLogTwist n t) * ψ.1 (m * n)‖
  let A : ℝ := ∑ m ∈ sm, ‖a m‖
  let B : ℝ := ∑ n ∈ sn, ‖b n‖
  have hraw : Real.pi * S ≤
      I + (2 * (K : ℝ) / (T * Real.log (4 / 3 : ℝ)) * A * B) *
        (Q : ℝ) ^ 2 := by
    simpa only [S, I, A, B] using
      pi_mul_sum_weighted_bilinearProductCutoffMaximum_le
        hK Q sm sn a b hT hmPos hnPos hprod
  calc
    S ≤ (I + (2 * (K : ℝ) / (T * Real.log (4 / 3 : ℝ)) * A * B) *
        (Q : ℝ) ^ 2) / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      simpa only [mul_comm] using hraw
    _ = 1 / Real.pi * I +
        2 * (K : ℝ) * (Q : ℝ) ^ 2 /
            (Real.pi * Real.log (4 / 3 : ℝ) * T) * A * B := by
      have hlog : Real.log (4 / 3 : ℝ) ≠ 0 :=
        (Real.log_pos (by norm_num)).ne'
      field_simp [Real.pi_ne_zero, hT.ne', hlog]
    _ = _ := by rfl

theorem sum_weighted_bilinearProductCutoffMaximum_subset_Ioc_le
    (Q m0 M n0 N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (sm sn : Finset ℕ)
    (hsm : sm ⊆ Finset.Ioc m0 (m0 + M))
    (hsn : sn ⊆ Finset.Ioc n0 (n0 + N))
    (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ ψ : primitiveCharacters q,
          bilinearProductCutoffMaximum
            ((m0 + M) * (n0 + N)) q ψ.1 sm sn a b) ≤
      1 / Real.pi *
        (∫ t in -T..T,
          perronEnvelope
              (Real.log (2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ))) t *
            ∑ q ∈ Finset.Ioc 0 Q,
              (q : ℝ) / (q.totient : ℝ) *
                ∑ ψ : primitiveCharacters q,
                  ‖∑ m ∈ sm, ∑ n ∈ sn,
                    (a m * natLogTwist m t) *
                      (b n * natLogTwist n t) * ψ.1 (m * n)‖) +
      2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ) * (Q : ℝ) ^ 2 /
          (Real.pi * Real.log (4 / 3 : ℝ) * T) *
        (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
  have hmUpperPos : 0 < m0 + M := by omega
  have hnUpperPos : 0 < n0 + N := by omega
  have hK : 0 < (m0 + M) * (n0 + N) :=
    Nat.mul_pos hmUpperPos hnUpperPos
  have hmPos : ∀ m ∈ sm, 0 < m := by
    intro m hm
    have hmBounds := Finset.mem_Ioc.mp (hsm hm)
    omega
  have hnPos : ∀ n ∈ sn, 0 < n := by
    intro n hn
    have hnBounds := Finset.mem_Ioc.mp (hsn hn)
    omega
  have hprod :
      ∀ m ∈ sm, ∀ n ∈ sn, m * n ≤ (m0 + M) * (n0 + N) := by
    intro m hm n hn
    exact Nat.mul_le_mul
      (Finset.mem_Ioc.mp (hsm hm)).2
      (Finset.mem_Ioc.mp (hsn hn)).2
  exact sum_weighted_bilinearProductCutoffMaximum_le
    hK Q sm sn a b hT hmPos hnPos hprod

theorem sum_weighted_norm_bilinear_natLogTwists_subset_Ioc_le
    (Q m0 M n0 N : ℕ) (sm sn : Finset ℕ)
    (hsm : sm ⊆ Finset.Ioc m0 (m0 + M))
    (hsn : sn ⊆ Finset.Ioc n0 (n0 + N))
    (a b : ℕ → ℂ) (t : ℝ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ psi : primitiveCharacters q,
          ‖∑ m ∈ sm, ∑ n ∈ sn,
            (a m * natLogTwist m t) *
              (b n * natLogTwist n t) * psi.1 (m * n)‖) ≤
      Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2) := by
  simpa only [norm_mul, norm_natLogTwist, mul_one] using
    sum_weighted_norm_bilinear_primitiveTwists_subset_Ioc_le
      Q m0 M n0 N sm sn hsm hsn
        (fun m ↦ a m * natLogTwist m t)
        (fun n ↦ b n * natLogTwist n t)

theorem sum_norm_le_sqrt_card_mul_sqrt_sum_sq
    {α : Type*} (s : Finset α) (a : α → ℂ) :
    (∑ x ∈ s, ‖a x‖) ≤
      Real.sqrt (s.card : ℝ) * Real.sqrt (∑ x ∈ s, ‖a x‖ ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s
    (fun x ↦ ‖a x‖) (fun _x ↦ (1 : ℝ))
  simpa only [mul_one, one_pow, Finset.sum_const_zero, Finset.sum_const,
    nsmul_eq_mul, mul_comm] using h

theorem sum_norm_le_sqrt_span_mul_sqrt_sum_sq
    {m0 M : ℕ} (s : Finset ℕ)
    (hs : s ⊆ Finset.Ioc m0 (m0 + M)) (a : ℕ → ℂ) :
    (∑ x ∈ s, ‖a x‖) ≤
      Real.sqrt (M : ℝ) * Real.sqrt (∑ x ∈ s, ‖a x‖ ^ 2) := by
  have hcardNat : s.card ≤ M := by
    have h := Finset.card_le_card hs
    simpa only [Nat.card_Ioc, Nat.add_sub_cancel_left] using h
  have hcardReal : (s.card : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hcardNat
  exact (sum_norm_le_sqrt_card_mul_sqrt_sum_sq s a).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcardReal)
      (Real.sqrt_nonneg _))

theorem sq_le_sqrt_add_sq_mul_sqrt_add_sq
    (M N Q : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hQ : 0 ≤ Q) :
    Q ^ 2 ≤ Real.sqrt (M + Q ^ 2) * Real.sqrt (N + Q ^ 2) := by
  have hQM : Q ≤ Real.sqrt (M + Q ^ 2) := by
    rw [Real.le_sqrt hQ (by positivity)]
    linarith
  have hQN : Q ≤ Real.sqrt (N + Q ^ 2) := by
    rw [Real.le_sqrt hQ (by positivity)]
    linarith
  simpa only [pow_two] using
    mul_le_mul hQM hQN hQ (Real.sqrt_nonneg _)

theorem sqrt_mul_sqrt_le_sqrt_product_endpoints
    (m0 M n0 N : ℕ) :
    Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) ≤
      Real.sqrt (((m0 + M) * (n0 + N) : ℕ) : ℝ) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg M)]
  apply Real.sqrt_le_sqrt
  norm_cast
  exact Nat.mul_le_mul (by omega) (by omega)

noncomputable def akbaryHambrookPerronTime (P : ℝ) : ℝ :=
  P * Real.sqrt P / Real.log (4 / 3 : ℝ)

theorem akbaryHambrookPerronTime_pos
    {P : ℝ} (hP : 1 ≤ P) :
    0 < akbaryHambrookPerronTime P := by
  unfold akbaryHambrookPerronTime
  positivity

theorem one_le_akbaryHambrookPerronTime_mul_log
    {P : ℝ} (hP : 1 ≤ P) :
    1 ≤ akbaryHambrookPerronTime P * Real.log (2 * P) := by
  have hc : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hsqrt : 1 ≤ Real.sqrt P := Real.one_le_sqrt.mpr hP
  have hscale : 1 ≤ P * Real.sqrt P := by
    simpa using mul_le_mul hP hsqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
  have harg : (4 / 3 : ℝ) ≤ 2 * P := by nlinarith
  have hlog : Real.log (4 / 3 : ℝ) ≤ Real.log (2 * P) :=
    Real.log_le_log (by norm_num) harg
  have hratio : 1 ≤ Real.log (2 * P) / Real.log (4 / 3 : ℝ) :=
    (le_div_iff₀ hc).2 (by simpa using hlog)
  unfold akbaryHambrookPerronTime
  calc
    P * Real.sqrt P / Real.log (4 / 3 : ℝ) * Real.log (2 * P) =
        (P * Real.sqrt P) *
          (Real.log (2 * P) / Real.log (4 / 3 : ℝ)) := by ring
    _ ≥ 1 * 1 := mul_le_mul hscale hratio (by norm_num) (by positivity)
    _ = 1 := one_mul 1

theorem add_log_div_le_of_le
    {A l x : ℝ} (hl : 0 < l) (hlx : l ≤ x)
    (hA : 1 ≤ A + Real.log l) :
    (A + Real.log x) / x ≤ (A + Real.log l) / l := by
  have hx : 0 < x := hl.trans_le hlx
  have hlog : Real.log x - Real.log l ≤ x / l - 1 := by
    rw [← Real.log_div hx.ne' hl.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hx hl)
  have hlog' : l * (Real.log x - Real.log l) ≤ x - l := by
    calc
      l * (Real.log x - Real.log l) ≤ l * (x / l - 1) :=
        mul_le_mul_of_nonneg_left hlog hl.le
      _ = x - l := by field_simp
  have hdelta : 0 ≤ x - l := sub_nonneg.mpr hlx
  have hdelta' : x - l ≤ (x - l) * (A + Real.log l) :=
    le_mul_of_one_le_right hdelta hA
  rw [div_le_div_iff₀ hx hl]
  calc
    (A + Real.log x) * l =
        (A + Real.log l) * l + l * (Real.log x - Real.log l) := by ring
    _ ≤ (A + Real.log l) * l + (x - l) := by gcongr
    _ ≤ (A + Real.log l) * l + (x - l) * (A + Real.log l) := by gcongr
    _ = (A + Real.log l) * x := by ring

theorem one_le_akbaryHambrook_optimized_log_constant :
    1 ≤
      (2 - (3 / 2 : ℝ) * Real.log 2 - Real.log (Real.log (4 / 3 : ℝ))) +
        Real.log (Real.log 2) := by
  have hc : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htwoc : 2 * Real.log (4 / 3 : ℝ) ≤ Real.log 2 := by
    calc
      2 * Real.log (4 / 3 : ℝ) = Real.log ((4 / 3 : ℝ) ^ 2) := by
        rw [Real.log_pow]
        norm_num
      _ ≤ Real.log 2 := Real.log_le_log (by positivity) (by norm_num)
  have hratio : (2 : ℝ) ≤ Real.log 2 / Real.log (4 / 3 : ℝ) := by
    rw [le_div_iff₀ hc]
    exact htwoc
  have hlogratio : Real.log 2 ≤
      Real.log (Real.log 2 / Real.log (4 / 3 : ℝ)) :=
    Real.log_le_log (by norm_num) hratio
  have hl_one : Real.log 2 ≤ 1 := by
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    1 ≤ 2 - (3 / 2 : ℝ) * Real.log 2 + Real.log 2 := by linarith
    _ ≤ 2 - (3 / 2 : ℝ) * Real.log 2 +
        Real.log (Real.log 2 / Real.log (4 / 3 : ℝ)) := by linarith
    _ = (2 - (3 / 2 : ℝ) * Real.log 2 -
          Real.log (Real.log (4 / 3 : ℝ))) +
        Real.log (Real.log 2) := by
      rw [Real.log_div hl.ne' hc.ne']
      ring

theorem akbaryHambrookPerronTime_error_le_bilinearConstant
    {P : ℝ} (hP : 1 ≤ P) :
    2 / Real.pi *
        (Real.log
            (Real.exp 1 * akbaryHambrookPerronTime P *
              Real.log (2 * P)) +
          P * Real.sqrt P /
            (Real.log (4 / 3 : ℝ) * akbaryHambrookPerronTime P)) /
        Real.log (2 * P) ≤
      akbaryHambrookBilinearConstant := by
  let c : ℝ := Real.log (4 / 3 : ℝ)
  let l : ℝ := Real.log 2
  let x : ℝ := Real.log (2 * P)
  let A : ℝ := 2 - (3 / 2 : ℝ) * l - Real.log c
  have hPpos : 0 < P := zero_lt_one.trans_le hP
  have hsqrt : 0 < Real.sqrt P := Real.sqrt_pos.2 hPpos
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hl : 0 < l := Real.log_pos (by norm_num)
  have htwoP : (2 : ℝ) ≤ 2 * P := by nlinarith
  have hx : 0 < x := Real.log_pos (by nlinarith)
  have hlx : l ≤ x := Real.log_le_log (by norm_num) htwoP
  have hlogP : x = l + Real.log P := by
    dsimp only [x, l]
    rw [Real.log_mul (by norm_num) hPpos.ne']
  have hsecond :
      P * Real.sqrt P /
          (c * akbaryHambrookPerronTime P) = 1 := by
    dsimp only [akbaryHambrookPerronTime, c]
    field_simp
  have hlogTime :
      Real.log (akbaryHambrookPerronTime P) =
        Real.log P + Real.log (Real.sqrt P) - Real.log c := by
    rw [akbaryHambrookPerronTime,
      Real.log_div (mul_ne_zero hPpos.ne' hsqrt.ne') hc.ne',
      Real.log_mul hPpos.ne' hsqrt.ne']
  have hlogArg :
      Real.log (Real.exp 1 * akbaryHambrookPerronTime P * x) =
        1 + (3 / 2 : ℝ) * Real.log P - Real.log c + Real.log x := by
    rw [show Real.exp 1 * akbaryHambrookPerronTime P * x =
        Real.exp 1 * (akbaryHambrookPerronTime P * x) by ring,
      Real.log_mul (Real.exp_ne_zero 1)
        (mul_ne_zero (akbaryHambrookPerronTime_pos hP).ne' hx.ne'),
      Real.log_exp,
      Real.log_mul (akbaryHambrookPerronTime_pos hP).ne' hx.ne', hlogTime,
      Real.log_sqrt hPpos.le]
    ring
  have hnorm :
      Real.log (Real.exp 1 * akbaryHambrookPerronTime P * x) +
          P * Real.sqrt P /
            (c * akbaryHambrookPerronTime P) =
        (3 / 2 : ℝ) * x + A + Real.log x := by
    rw [hlogArg, hsecond]
    dsimp only [A]
    rw [hlogP]
    ring
  have hA : 1 ≤ A + Real.log l := by
    simpa only [A, l, c] using one_le_akbaryHambrook_optimized_log_constant
  have hmain : (A + Real.log x) / x ≤ (A + Real.log l) / l :=
    add_log_div_le_of_le hl hlx hA
  unfold akbaryHambrookBilinearConstant
  change 2 / Real.pi *
      (Real.log (Real.exp 1 * akbaryHambrookPerronTime P * x) +
        P * Real.sqrt P / (c * akbaryHambrookPerronTime P)) / x ≤ _
  rw [hnorm]
  calc
    2 / Real.pi * ((3 / 2 : ℝ) * x + A + Real.log x) / x =
        2 / Real.pi * ((3 / 2 : ℝ) + (A + Real.log x) / x) := by
      field_simp
      ring
    _ ≤ 2 / Real.pi * ((3 / 2 : ℝ) + (A + Real.log l) / l) := by
      gcongr
    _ = 2 / Real.pi *
        (2 + Real.log (Real.log 2 / Real.log (4 / 3 : ℝ))) /
          Real.log 2 := by
      dsimp only [A, l, c]
      rw [Real.log_div hl.ne' hc.ne']
      field_simp
      ring

theorem perronEnvelope_nonneg (B t : ℝ) :
    0 ≤ perronEnvelope B t := by
  simp only [perronEnvelope]
  split_ifs
  · positivity
  · exact inv_nonneg.mpr (le_max_of_le_left (abs_nonneg t))

theorem integral_perronEnvelope_eq_two_mul_log
    {B T : ℝ} (hB : 0 < B) (hT : 0 < T) (hBT : 1 ≤ T * B) :
    (∫ t in -T..T, perronEnvelope B t) =
      2 * Real.log (Real.exp 1 * T * B) := by
  have hinvT : B⁻¹ ≤ T := (inv_le_iff_one_le_mul₀ hB).2 hBT
  have hcont : Continuous (perronEnvelope B) := continuous_perronEnvelope hB.le
  have hzeroInv : (∫ t in 0..B⁻¹, perronEnvelope B t) = 1 := by
    rw [intervalIntegral.integral_congr (f := perronEnvelope B)
      (g := fun _ ↦ B)]
    · simp [hB.ne']
    · intro t ht
      rw [Set.uIcc_of_le (inv_nonneg.mpr hB.le)] at ht
      rw [perronEnvelope, if_neg hB.ne', abs_of_nonneg ht.1,
        max_eq_right ht.2, inv_inv]
  have hinvTop : (∫ t in B⁻¹..T, perronEnvelope B t) =
      Real.log (T * B) := by
    rw [intervalIntegral.integral_congr (f := perronEnvelope B)
      (g := fun t ↦ t⁻¹)]
    · rw [integral_inv_of_pos (inv_pos.mpr hB) hT]
      congr 1
      field_simp
    · intro t ht
      rw [Set.uIcc_of_le hinvT] at ht
      have ht0 : 0 ≤ t := (inv_pos.mpr hB).le.trans ht.1
      rw [perronEnvelope, if_neg hB.ne', abs_of_nonneg ht0,
        max_eq_left ht.1]
  have hzeroTop : (∫ t in 0..T, perronEnvelope B t) =
      1 + Real.log (T * B) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
      hzeroInv, hinvTop]
  have hneg : (∫ t in -T..0, perronEnvelope B t) =
      ∫ t in 0..T, perronEnvelope B t := by
    calc
      (∫ t in -T..0, perronEnvelope B t) =
          ∫ t in 0..T, perronEnvelope B (-t) := by
            symm
            have h := intervalIntegral.integral_comp_neg
              (a := 0) (b := T) (f := perronEnvelope B)
            rw [neg_zero] at h
            exact h
      _ = ∫ t in 0..T, perronEnvelope B t := by
        apply intervalIntegral.integral_congr
        intro t _ht
        simp [perronEnvelope]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
    hneg, hzeroTop]
  have hTB : T * B ≠ 0 := mul_ne_zero hT.ne' hB.ne'
  rw [show Real.exp 1 * T * B = Real.exp 1 * (T * B) by ring,
    Real.log_mul (Real.exp_ne_zero 1) hTB, Real.log_exp]
  ring

theorem sum_weighted_bilinearProductCutoffMaximum_subset_Ioc_le_preoptimized
    (Q m0 M n0 N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (sm sn : Finset ℕ)
    (hsm : sm ⊆ Finset.Ioc m0 (m0 + M))
    (hsn : sn ⊆ Finset.Ioc n0 (n0 + N))
    (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
    (hregime :
      1 ≤ T * Real.log
        (2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ))) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ psi : primitiveCharacters q,
          bilinearProductCutoffMaximum
            ((m0 + M) * (n0 + N)) q psi.1 sm sn a b) ≤
      (Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2)) *
      (2 / Real.pi * Real.log
          (Real.exp 1 * T *
            Real.log
              (2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ))) +
        2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ) *
            Real.sqrt (((m0 + M) * (n0 + N) : ℕ) : ℝ) /
          (Real.pi * Real.log (4 / 3 : ℝ) * T)) := by
  let K : ℕ := (m0 + M) * (n0 + N)
  let P : ℝ := (K : ℝ)
  let B : ℝ := Real.log (2 * P)
  let D : ℝ := Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
    Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2)
  let EA : ℝ := Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2)
  let EB : ℝ := Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2)
  let G : ℝ := D * EA * EB
  let LA : ℝ := ∑ m ∈ sm, ‖a m‖
  let LB : ℝ := ∑ n ∈ sn, ‖b n‖
  let S : ℝ → ℝ := fun t ↦
    ∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ psi : primitiveCharacters q,
          ‖∑ m ∈ sm, ∑ n ∈ sn,
            (a m * natLogTwist m t) *
              (b n * natLogTwist n t) * psi.1 (m * n)‖
  let I : ℝ := ∫ t in -T..T, perronEnvelope B t * S t
  let L : ℝ := ∑ q ∈ Finset.Ioc 0 Q,
    (q : ℝ) / (q.totient : ℝ) *
      ∑ psi : primitiveCharacters q,
        bilinearProductCutoffMaximum K q psi.1 sm sn a b
  have hK : 0 < K := by
    exact Nat.mul_pos (by omega) (by omega)
  have hP : 1 ≤ P := by
    dsimp only [P]
    exact_mod_cast hK
  have hB : 0 < B := by
    dsimp only [B]
    exact Real.log_pos (by nlinarith)
  have hS : Continuous S := by
    dsimp only [S, natLogTwist]
    fun_prop
  have hphase (t : ℝ) : S t ≤ G := by
    simpa only [S, G, D, EA, EB] using
      sum_weighted_norm_bilinear_natLogTwists_subset_Ioc_le
        Q m0 M n0 N sm sn hsm hsn a b t
  have hI : I ≤ 2 * Real.log (Real.exp 1 * T * B) * G := by
    have hf : IntervalIntegrable (fun t ↦ perronEnvelope B t * S t)
        volume (-T) T :=
      ((continuous_perronEnvelope hB.le).mul hS).intervalIntegrable _ _
    have hg : IntervalIntegrable (fun t ↦ perronEnvelope B t * G)
        volume (-T) T :=
      ((continuous_perronEnvelope hB.le).mul continuous_const).intervalIntegrable _ _
    calc
      I ≤ ∫ t in -T..T, perronEnvelope B t * G := by
        dsimp only [I]
        exact intervalIntegral.integral_mono_on (by linarith) hf hg
          (fun t _ht ↦ mul_le_mul_of_nonneg_left (hphase t)
            (perronEnvelope_nonneg B t))
      _ = (∫ t in -T..T, perronEnvelope B t) * G := by
        rw [intervalIntegral.integral_mul_const]
      _ = 2 * Real.log (Real.exp 1 * T * B) * G := by
        rw [integral_perronEnvelope_eq_two_mul_log hB hT]
        simpa only [B, P, K] using hregime
  have hbase : L ≤
      1 / Real.pi * I +
        2 * P * (Q : ℝ) ^ 2 /
            (Real.pi * Real.log (4 / 3 : ℝ) * T) * LA * LB := by
    simpa only [L, I, S, B, P, K, LA, LB] using
      sum_weighted_bilinearProductCutoffMaximum_subset_Ioc_le
        Q m0 M n0 N hM hN sm sn hsm hsn a b hT
  have hmain : 1 / Real.pi * I ≤
      G * (2 / Real.pi * Real.log (Real.exp 1 * T * B)) := by
    calc
      1 / Real.pi * I ≤
          1 / Real.pi *
            (2 * Real.log (Real.exp 1 * T * B) * G) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
      _ = G * (2 / Real.pi * Real.log (Real.exp 1 * T * B)) := by ring
  have hLA : LA ≤ Real.sqrt (M : ℝ) * EA := by
    simpa only [LA, EA] using
      sum_norm_le_sqrt_span_mul_sqrt_sum_sq sm hsm a
  have hLB : LB ≤ Real.sqrt (N : ℝ) * EB := by
    simpa only [LB, EB] using
      sum_norm_le_sqrt_span_mul_sqrt_sum_sq sn hsn b
  have hQL : (Q : ℝ) ^ 2 ≤ D := by
    simpa only [D] using sq_le_sqrt_add_sq_mul_sqrt_add_sq
      (M : ℝ) (N : ℝ) (Q : ℝ) (by positivity) (by positivity) (by positivity)
  have hspan : Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) ≤ Real.sqrt P := by
    simpa only [P, K] using sqrt_mul_sqrt_le_sqrt_product_endpoints m0 M n0 N
  have hLALB : LA * LB ≤
      Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * EA * EB := by
    calc
      LA * LB ≤ (Real.sqrt (M : ℝ) * EA) *
          (Real.sqrt (N : ℝ) * EB) :=
        mul_le_mul hLA hLB (by positivity) (by positivity)
      _ = Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * EA * EB := by ring
  have hcore : (Q : ℝ) ^ 2 * LA * LB ≤ D * Real.sqrt P * EA * EB := by
    calc
      (Q : ℝ) ^ 2 * LA * LB ≤ D *
          (Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * EA * EB) := by
        calc
          (Q : ℝ) ^ 2 * LA * LB = (Q : ℝ) ^ 2 * (LA * LB) := by ring
          _ ≤ D * (Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * EA * EB) :=
            mul_le_mul hQL hLALB (by positivity) (by positivity)
      _ ≤ D * (Real.sqrt P * EA * EB) := by gcongr
      _ = D * Real.sqrt P * EA * EB := by ring
  have herror :
      2 * P * (Q : ℝ) ^ 2 /
            (Real.pi * Real.log (4 / 3 : ℝ) * T) * LA * LB ≤
        G * (2 * P * Real.sqrt P /
          (Real.pi * Real.log (4 / 3 : ℝ) * T)) := by
    have hc : 0 ≤ 2 * P /
        (Real.pi * Real.log (4 / 3 : ℝ) * T) := by positivity
    calc
      2 * P * (Q : ℝ) ^ 2 /
            (Real.pi * Real.log (4 / 3 : ℝ) * T) * LA * LB =
          (2 * P / (Real.pi * Real.log (4 / 3 : ℝ) * T)) *
            ((Q : ℝ) ^ 2 * LA * LB) := by ring
      _ ≤ (2 * P / (Real.pi * Real.log (4 / 3 : ℝ) * T)) *
          (D * Real.sqrt P * EA * EB) :=
        mul_le_mul_of_nonneg_left hcore hc
      _ = G * (2 * P * Real.sqrt P /
          (Real.pi * Real.log (4 / 3 : ℝ) * T)) := by
        dsimp only [G]
        ring
  change L ≤ G *
    (2 / Real.pi * Real.log (Real.exp 1 * T * B) +
      2 * P * Real.sqrt P /
        (Real.pi * Real.log (4 / 3 : ℝ) * T))
  calc
    L ≤ 1 / Real.pi * I +
        2 * P * (Q : ℝ) ^ 2 /
          (Real.pi * Real.log (4 / 3 : ℝ) * T) * LA * LB := hbase
    _ ≤ G * (2 / Real.pi * Real.log (Real.exp 1 * T * B)) +
        G * (2 * P * Real.sqrt P /
          (Real.pi * Real.log (4 / 3 : ℝ) * T)) := add_le_add hmain herror
    _ = G *
        (2 / Real.pi * Real.log (Real.exp 1 * T * B) +
          2 * P * Real.sqrt P /
            (Real.pi * Real.log (4 / 3 : ℝ) * T)) := by ring

end PrimeGap186
