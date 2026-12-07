/-
Adapted from OpenAI, PrimeGaps186 (Apache-2.0), commit 61340d0.
See LICENSE-Apache-2.0.txt and NOTICE-PrimeGaps186.md.
Ported selected declarations to Mathlib v4.32.1.
-/
import PrimeGap176.Upstream.DirichletStripBounds

noncomputable section

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Asymptotics Complex Filter Set

noncomputable def zetaFractionalTail (u : ℝ) : ℂ :=
  (Ioi (1 : ℝ)).indicator (fun x : ℝ => ((Int.fract x : ℝ) : ℂ)) u

noncomputable def zetaFractionalMellin (s : ℂ) : ℂ :=
  mellin zetaFractionalTail (-s)

theorem measurable_zetaFractionalTail :
    Measurable zetaFractionalTail :=
  (Complex.continuous_ofReal.measurable.comp measurable_fract).indicator
    measurableSet_Ioi

theorem norm_zetaFractionalTail_le_one (u : ℝ) :
    ‖zetaFractionalTail u‖ ≤ 1 := by
  by_cases hu : 1 < u
  · simpa [zetaFractionalTail, hu, Complex.norm_real, Real.norm_eq_abs,
      Int.abs_fract] using
      (Int.fract_lt_one u).le
  · simp [zetaFractionalTail, hu]

theorem locallyIntegrable_zetaFractionalTail :
    LocallyIntegrable zetaFractionalTail := by
  refine (locallyIntegrable_const (1 : ℂ)).mono
    measurable_zetaFractionalTail.aestronglyMeasurable ?_
  filter_upwards with u
  simpa using norm_zetaFractionalTail_le_one u

theorem zetaFractionalTail_isBigO_atTop :
    zetaFractionalTail =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  refine isBigO_iff.mpr ⟨1, Eventually.of_forall fun u => ?_⟩
  simpa using norm_zetaFractionalTail_le_one u

theorem zetaFractionalTail_isBigO_nhdsGT_zero (b : ℝ) :
    zetaFractionalTail =O[𝓝[>] 0] (fun u : ℝ => u ^ (-b)) := by
  have hsmall : ∀ᶠ u : ℝ in 𝓝[>] 0, u < 1 :=
    Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [hsmall] with u hu
  simp [zetaFractionalTail, not_lt.mpr hu.le]

theorem mellinConvergent_zetaFractionalTail
    {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent zetaFractionalTail (-s) := by
  refine mellinConvergent_of_isBigO_rpow
    (a := 0) (b := (-s).re - 1)
    (locallyIntegrable_zetaFractionalTail.locallyIntegrableOn (Ioi 0))
    (by simpa using zetaFractionalTail_isBigO_atTop) ?_
    (zetaFractionalTail_isBigO_nhdsGT_zero ((-s).re - 1)) ?_
  · simpa using hs
  · linarith

theorem differentiableAt_zetaFractionalMellin
    {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ zetaFractionalMellin s := by
  have hMellin : DifferentiableAt ℂ (mellin zetaFractionalTail) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow
      (a := 0) (b := (-s).re - 1)
      (locallyIntegrable_zetaFractionalTail.locallyIntegrableOn (Ioi 0))
      (by simpa using zetaFractionalTail_isBigO_atTop) ?_
      (zetaFractionalTail_isBigO_nhdsGT_zero ((-s).re - 1)) ?_
    · simpa using hs
    · linarith
  exact hMellin.comp s differentiableAt_id.neg

theorem zetaFractionalMellin_eq_integral (s : ℂ) :
    zetaFractionalMellin s =
      ∫ u in Ioi (1 : ℝ),
        (((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))) := by
  rw [zetaFractionalMellin, mellin]
  simp only [smul_eq_mul]
  calc
    (∫ u : ℝ in Ioi 0,
        (u : ℂ) ^ (-s - 1) * zetaFractionalTail u) =
        ∫ u : ℝ in Ioi 0, (Ioi (1 : ℝ)).indicator
          (fun x : ℝ =>
            (x : ℂ) ^ (-s - 1) * ((Int.fract x : ℝ) : ℂ)) u := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      by_cases hu : 1 < u <;> simp [zetaFractionalTail, hu]
    _ = ∫ u : ℝ in Ioi (0 : ℝ) ∩ Ioi 1,
        (u : ℂ) ^ (-s - 1) * ((Int.fract u : ℝ) : ℂ) := by
      rw [setIntegral_indicator measurableSet_Ioi]
    _ = ∫ u : ℝ in Ioi 1,
        (u : ℂ) ^ (-s - 1) * ((Int.fract u : ℝ) : ℂ) := by
      rw [Ioi_inter_Ioi, max_eq_right zero_le_one]
    _ = ∫ u : ℝ in Ioi 1,
        ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [show -s - 1 = -(s + 1) by ring, mul_comm]

theorem norm_zetaFractionalMellin_le
    {s : ℂ} (hs : 0 < s.re) :
    ‖zetaFractionalMellin s‖ ≤ 1 / s.re := by
  rw [zetaFractionalMellin_eq_integral]
  have hmajorant : IntegrableOn
      (fun u : ℝ => u ^ (-(s.re + 1))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hconvergent := mellinConvergent_zetaFractionalTail hs
  rw [MellinConvergent] at hconvergent
  have hrestricted :=
    hconvergent.mono_set (Ioi_subset_Ioi zero_le_one)
  have hintegrable : IntegrableOn
      (fun u : ℝ =>
        ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)))
      (Ioi 1) := by
    refine hrestricted.congr_fun ?_ measurableSet_Ioi
    intro u hu
    simp only [smul_eq_mul]
    rw [zetaFractionalTail, indicator_of_mem hu, mul_comm]
    congr 1
    ring_nf
  have hbound : ∀ᵐ (u : ℝ) ∂volume.restrict (Ioi 1),
      ‖((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖ ≤
        u ^ (-(s.re + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hu)]
    simp only [neg_re, add_re, one_re, Complex.norm_real, Real.norm_eq_abs,
      Int.abs_fract]
    exact mul_le_of_le_one_left
      (Real.rpow_nonneg (zero_lt_one.trans hu).le _)
      (Int.fract_lt_one u).le
  calc
    ‖∫ u : ℝ in Ioi 1,
        ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖ ≤
        ∫ u : ℝ in Ioi 1,
          ‖((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ in Ioi 1, u ^ (-(s.re + 1)) :=
      setIntegral_mono_ae_restrict hintegrable.norm hmajorant hbound
    _ = 1 / s.re := by
      rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
      field_simp [hs.ne']
      ring

theorem unit_partialSums_isBigO :
    (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
  simpa [Nat.card_Icc] using
    (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)

theorem riemannZeta_eq_pole_sub_mellin
    {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * zetaFractionalMellin s := by
  have hseries :
      riemannZeta s =
        s * ∫ u : ℝ in Ioi 1,
          (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, (1 : ℂ)) *
            (u : ℂ) ^ (-(s + 1)) := by
    have h := LSeries_eq_mul_integral_of_nonneg
      (fun _ : ℕ => (1 : ℝ)) (r := 1) zero_le_one hs
      unit_partialSums_isBigO (fun _ => zero_le_one)
    calc
      riemannZeta s = LSeries (1 : ℕ → ℂ) s :=
        (LSeries_one_eq_riemannZeta hs).symm
      _ = LSeries (fun _ : ℕ => ((1 : ℝ) : ℂ)) s := by
        apply LSeries_congr
        simp
      _ = s * ∫ u : ℝ in Ioi 1,
          (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, (1 : ℂ)) *
            (u : ℂ) ^ (-(s + 1)) := by simpa using h
  have hfloor :
      (∫ u : ℝ in Ioi 1,
          (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, (1 : ℂ)) *
            (u : ℂ) ^ (-(s + 1))) =
        ∫ u : ℝ in Ioi 1,
          ((u : ℂ) - ((Int.fract u : ℝ) : ℂ)) *
            (u : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 ≤ u := (zero_lt_one.trans hu).le
    have hfloorReal : (⌊u⌋₊ : ℝ) = u - Int.fract u := by
      rw [natCast_floor_eq_intCast_floor hu0]
      linarith [Int.floor_add_fract u]
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
      Nat.add_sub_cancel, mul_one]
    rw [← Complex.ofReal_natCast, hfloorReal, Complex.ofReal_sub]
  rw [hfloor] at hseries
  have hpure : IntegrableOn
      (fun u : ℝ => (u : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simpa using hs) zero_lt_one
  have hfrac : IntegrableOn
      (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) *
        (u : ℂ) ^ (-(s + 1))) (Ioi 1) := by
    have hconv := mellinConvergent_zetaFractionalTail (zero_lt_one.trans hs)
    rw [MellinConvergent] at hconv
    have hrestrict := hconv.mono_set (Ioi_subset_Ioi zero_le_one)
    refine hrestrict.congr_fun ?_ measurableSet_Ioi
    intro u hu
    simp only [smul_eq_mul]
    rw [zetaFractionalTail, indicator_of_mem hu, mul_comm]
    congr 1
    ring_nf
  have hpoint : ∀ u ∈ Ioi (1 : ℝ),
      ((u : ℂ) - ((Int.fract u : ℝ) : ℂ)) *
          (u : ℂ) ^ (-(s + 1)) =
        (u : ℂ) ^ (-s) -
          ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) := by
    intro u hu
    rw [sub_mul]
    congr 2
    have hu0 : (u : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hu).ne'
    calc
      (u : ℂ) * (u : ℂ) ^ (-(s + 1)) =
          (u : ℂ) ^ 1 * (u : ℂ) ^ (-(s + 1)) := by rw [cpow_one]
      _ = (u : ℂ) ^ (1 + -(s + 1)) := (cpow_add _ _ hu0).symm
      _ = (u : ℂ) ^ (-s) := by congr 1; ring
  have hintegral :
      (∫ u : ℝ in Ioi 1,
          ((u : ℂ) - ((Int.fract u : ℝ) : ℂ)) *
            (u : ℂ) ^ (-(s + 1))) =
        (∫ u : ℝ in Ioi 1, (u : ℂ) ^ (-s)) -
          ∫ u : ℝ in Ioi 1,
            ((Int.fract u : ℝ) : ℂ) *
              (u : ℂ) ^ (-(s + 1)) := by
    rw [← integral_sub hpure hfrac]
    exact setIntegral_congr_fun measurableSet_Ioi hpoint
  rw [hintegral,
    integral_Ioi_cpow_of_lt (by simpa using hs) zero_lt_one,
    Complex.ofReal_one, one_cpow, ← zetaFractionalMellin_eq_integral] at hseries
  have hpole : -1 / (-s + 1) = 1 / (s - 1) := by
    rw [show -s + 1 = -(s - 1) by ring, div_neg]
    ring
  calc
    riemannZeta s = s * (-1 / (-s + 1) - zetaFractionalMellin s) := hseries
    _ = s / (s - 1) - s * zetaFractionalMellin s := by
      rw [hpole]
      ring

theorem riemannZeta₁_eq_abelIntegral
    (s : ℂ) (hs : 0 < s.re) :
    riemannZeta₁ s =
      s - s * (s - 1) *
        ∫ u in Set.Ioi (1 : ℝ),
          (((Int.fract u : ℝ) : ℂ) *
            (u : ℂ) ^ (-(s + 1))) := by
  let U : Set ℂ := {z | 0 < z.re}
  let rhs : ℂ → ℂ := fun z =>
    z - z * (z - 1) * zetaFractionalMellin z
  have hUopen : IsOpen U := isOpen_lt continuous_const continuous_re
  have hleft : AnalyticOnNhd ℂ riemannZeta₁ U :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hUopen
  have hright : AnalyticOnNhd ℂ rhs U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUopen
    exact (differentiableAt_id.sub
      ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
        (differentiableAt_zetaFractionalMellin hz))).differentiableWithinAt
  have heq : Set.EqOn riemannZeta₁ rhs U := by
    refine hleft.eqOn_of_preconnected_of_eventuallyEq hright
      (convex_halfSpace_re_gt 0).isPreconnected
      (show (2 : ℂ) ∈ U by simp [U]) ?_
    refine eventually_of_mem
      ((isOpen_lt continuous_const continuous_re).mem_nhds
        (show 1 < (2 : ℂ).re by norm_num)) ?_
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h
      subst z
      norm_num at hz
    have hfactor : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1]
      field_simp
    rw [hfactor, riemannZeta_eq_pole_sub_mellin hz]
    dsimp [rhs]
    field_simp
  rw [heq hs]
  dsimp [rhs]
  rw [zetaFractionalMellin_eq_integral]

theorem norm_riemannZeta₁_le_abel
    (s : ℂ) (hs : 0 < s.re) :
    ‖riemannZeta₁ s‖ ≤
      ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re := by
  rw [riemannZeta₁_eq_abelIntegral s hs,
    ← zetaFractionalMellin_eq_integral]
  calc
    ‖s - s * (s - 1) * zetaFractionalMellin s‖ ≤
        ‖s‖ + ‖s * (s - 1) * zetaFractionalMellin s‖ := norm_sub_le _ _
    _ = ‖s‖ + ‖s‖ * ‖s - 1‖ * ‖zetaFractionalMellin s‖ := by
      rw [norm_mul, norm_mul]
    _ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ * (1 / s.re) := by
      gcongr
      exact norm_zetaFractionalMellin_le hs
    _ = ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re := by ring

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set

theorem even_one_mod_one :
    (1 : DirichletCharacter ℂ 1).Even := by
  rw [DirichletCharacter.Even]
  exact map_one _

theorem radiusFourSphere_geometry
    (t : ℝ) (z : ℂ)
    (hz : z ∈ sphere ((2 : ℂ) + t * I) 4) :
    -(2 : ℝ) ≤ z.re ∧ z.re ≤ 6 ∧
      |z.im| + 2 ≤ 3 * (|t| + 2) ∧
        ‖z‖ ≤ 3 * (|t| + 2) := by
  have hdist : ‖z - ((2 : ℂ) + t * I)‖ = 4 := by
    simpa [mem_sphere, Complex.dist_eq] using hz
  have hre : |z.re - 2| ≤ 4 := by
    simpa using (Complex.abs_re_le_norm (z - ((2 : ℂ) + t * I))).trans hdist.le
  have him : |z.im - t| ≤ 4 := by
    simpa using (Complex.abs_im_le_norm (z - ((2 : ℂ) + t * I))).trans hdist.le
  have hi := (abs_add_le (z.im - t) t).trans (add_le_add him (le_refl |t|))
  rw [sub_add_cancel] at hi
  have hn := norm_le_of_mem_closedBall (sphere_subset_closedBall hz)
  have hc : ‖(2 : ℂ) + t * I‖ ≤ 2 + |t| := by
    simpa [Real.norm_eq_abs] using norm_add_le (2 : ℂ) ((t : ℂ) * I)
  obtain ⟨hrelo, hrehi⟩ := abs_le.mp hre
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    linarith only [hrelo, hrehi, hi, hn, hc, abs_nonneg t]

theorem exists_pos_norm_riemannZeta₁_closedBall_one_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖riemannZeta₁ z‖ ≤ C := by
  have hball : IsCompact (closedBall (0 : ℂ) 1) :=
    isCompact_closedBall (0 : ℂ) 1
  obtain ⟨C, hC⟩ := hball.exists_bound_of_continuousOn
    differentiable_riemannZeta₁.continuous.continuousOn
  refine ⟨max C 0 + 1, by linarith [le_max_right C 0], ?_⟩
  intro z hz
  exact (hC z hz).trans (by linarith [le_max_left C 0])

theorem natCast_le_two_pow (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

theorem riemannZeta₁_eq_reflection_of_re_le
    (s : ℂ) (hs0 : s ≠ 0) (hs : s.re ≤ (1 / 2 : ℝ)) :
    riemannZeta₁ s =
      (1 - s) / s * riemannZeta₁ (1 - s) *
        (DirichletCharacter.gammaFactor
            (1 : DirichletCharacter ℂ 1) (1 - s) /
          DirichletCharacter.gammaFactor
            (1 : DirichletCharacter ℂ 1) s) := by
  have hs1 : s ≠ 1 := by
    intro h
    subst s
    norm_num at hs
  have hreflect0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hGammaReflect : Gammaℝ (1 - s) ≠ 0 :=
    Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hGammaR :
      riemannZeta₁ s =
        (1 - s) / s * riemannZeta₁ (1 - s) *
          (Gammaℝ (1 - s) / Gammaℝ s) := by
    by_cases hGamma : Gammaℝ s = 0
    · obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hGamma
      have hn0 : n ≠ 0 := by
        intro hn0
        subst n
        exact hs0 (by simpa using hn)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hzeta : riemannZeta (-(2 * ((k + 1 : ℕ) : ℂ))) = 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using
          riemannZeta_neg_two_mul_nat_add_one k
      have harg1 : -(2 * ((k + 1 : ℕ) : ℂ)) ≠ 1 := by
        intro h
        have hreal := congrArg Complex.re h
        norm_num at hreal
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      have hsub : -(2 * ((k + 1 : ℕ) : ℂ)) - 1 ≠ 0 :=
        sub_ne_zero.mpr harg1
      have hfactor := riemannZeta_eq_inv_sub_mul harg1
      rw [hzeta] at hfactor
      have hinv : (-(2 * ((k + 1 : ℕ) : ℂ)) - 1)⁻¹ ≠ 0 :=
        inv_ne_zero hsub
      have hzeta1 : riemannZeta₁ (-(2 * ((k + 1 : ℕ) : ℂ))) = 0 :=
        (mul_eq_zero.mp hfactor.symm).resolve_left hinv
      have hden : Gammaℝ (-(2 * ((k + 1 : ℕ) : ℂ))) = 0 := by
        simpa [hn] using hGamma
      rw [hn, hzeta1, hden]
      simp
    · have hreflected :
          completedRiemannZeta (1 - s) =
            riemannZeta (1 - s) * Gammaℝ (1 - s) := by
        symm
        exact (eq_div_iff hGammaReflect).mp
          (riemannZeta_def_of_ne_zero hreflect0)
      have hzeta :
          riemannZeta s =
            riemannZeta (1 - s) * Gammaℝ (1 - s) / Gammaℝ s := by
        rw [riemannZeta_def_of_ne_zero hs0,
          ← completedRiemannZeta_one_sub s, hreflected]
      have hreg : riemannZeta₁ s = (s - 1) * riemannZeta s := by
        rw [riemannZeta_eq_inv_sub_mul hs1]
        field_simp
      have hreflect1 : 1 - s ≠ 1 := by
        intro h
        apply hs0
        linear_combination -h
      have hregReflect :
          riemannZeta₁ (1 - s) =
            ((1 - s) - 1) * riemannZeta (1 - s) := by
        rw [riemannZeta_eq_inv_sub_mul hreflect1]
        field_simp
      rw [hreg, hzeta, hregReflect]
      field_simp [hs0, hGamma]
      ring
  rw [even_one_mod_one.gammaFactor_def, even_one_mod_one.gammaFactor_def]
  exact hGammaR

theorem exists_nat_norm_riemannZeta₁_radiusFourSphere_le :
    ∃ E : ℕ, 1 ≤ E ∧
      ∀ (t : ℝ) (z : ℂ),
        z ∈ sphere ((2 : ℂ) + t * I) 4 →
          ‖riemannZeta₁ z‖ ≤ (|t| + 2) ^ E := by
  obtain ⟨Ccompact, hCcompact, hcompact⟩ :=
    exists_pos_norm_riemannZeta₁_closedBall_one_le
  obtain ⟨Cgamma, hCgamma, hgamma⟩ :=
    exists_norm_gammaFactor_ratio_fixedStrip_le
  let K : ℝ := max Ccompact (4 * Cgamma * 3 ^ 11)
  obtain ⟨n : ℕ, hn⟩ := exists_nat_ge K
  refine ⟨n + 19, by omega, ?_⟩
  intro t z hz
  obtain ⟨hzlo, hzhi, hzheight, hznorm⟩ :=
    radiusFourSphere_geometry t z hz
  let T : ℝ := |t| + 2
  have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg t]
  have hT1 : (1 : ℝ) ≤ T := one_le_two.trans hT2
  have hT0 : (0 : ℝ) ≤ T := zero_le_one.trans hT1
  have hzsub : ‖z - 1‖ ≤ 4 * T := by
    calc
      ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 3 * T + 1 := add_le_add (by simpa [T] using hznorm) (by norm_num)
      _ ≤ 4 * T := by linarith
  have hKpow : K ≤ T ^ n := by
    calc
      K ≤ (n : ℝ) := hn
      _ ≤ 2 ^ n := natCast_le_two_pow n
      _ ≤ T ^ n := pow_le_pow_left₀ (by norm_num) hT2 n
  by_cases hright : (1 / 2 : ℝ) ≤ z.re
  · have habel := norm_riemannZeta₁_le_abel z (by linarith)
    have hrightBound : ‖riemannZeta₁ z‖ ≤ T ^ 7 := by
      calc
        ‖riemannZeta₁ z‖ ≤ ‖z‖ + ‖z‖ * ‖z - 1‖ / z.re := habel
        _ ≤ 3 * T + (3 * T) * (4 * T) / (1 / 2 : ℝ) := by
          gcongr
        _ = 3 * T + 24 * T ^ 2 := by ring
        _ ≤ T ^ 7 := by
          have hT5 : (32 : ℝ) ≤ T ^ 5 := by
            have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT2 5
            norm_num at h
            exact h
          have hT7 : 32 * T ^ 2 ≤ T ^ 7 := by
            calc
              32 * T ^ 2 ≤ T ^ 5 * T ^ 2 :=
                mul_le_mul_of_nonneg_right hT5 (sq_nonneg T)
              _ = T ^ 7 := by ring
          nlinarith [sq_nonneg T]
    exact hrightBound.trans (pow_le_pow_right₀ hT1 (by omega))
  · have hzleft : z.re ≤ (1 / 2 : ℝ) := le_of_not_ge hright
    by_cases hzsmall : ‖z‖ ≤ 1
    · have hzball : z ∈ closedBall (0 : ℂ) 1 := by
        simpa [mem_closedBall, dist_zero_right] using hzsmall
      have hC : Ccompact ≤ K := le_max_left _ _
      calc
        ‖riemannZeta₁ z‖ ≤ Ccompact := hcompact z hzball
        _ ≤ K := hC
        _ ≤ T ^ n := hKpow
        _ ≤ T ^ (n + 19) := pow_le_pow_right₀ hT1 (by omega)
    · have hz0 : z ≠ 0 := by
        intro h
        subst z
        simp at hzsmall
      have hreflect := riemannZeta₁_eq_reflection_of_re_le z hz0 hzleft
      have hreflectRe : (1 / 2 : ℝ) ≤ (1 - z).re := by simp; linarith
      have hreflectNorm : ‖1 - z‖ ≤ 4 * T := by
        calc
          ‖1 - z‖ = ‖z - 1‖ := by
            rw [show 1 - z = -(z - 1) by ring, norm_neg]
          _ ≤ 4 * T := hzsub
      have hreflectSub : ‖(1 - z) - 1‖ ≤ 3 * T := by
        simpa only [sub_sub_cancel_left, norm_neg] using
          (show ‖z‖ ≤ 3 * T by simpa [T] using hznorm)
      have hreflectAbel := norm_riemannZeta₁_le_abel (1 - z) (by linarith)
      have hreflectBound : ‖riemannZeta₁ (1 - z)‖ ≤ T ^ 7 := by
        calc
          ‖riemannZeta₁ (1 - z)‖ ≤
              ‖1 - z‖ + ‖1 - z‖ * ‖(1 - z) - 1‖ / (1 - z).re :=
            hreflectAbel
          _ ≤ 4 * T + (4 * T) * (3 * T) / (1 / 2 : ℝ) := by
            gcongr
          _ = 4 * T + 24 * T ^ 2 := by ring
          _ ≤ T ^ 7 := by
            have hT5 : (32 : ℝ) ≤ T ^ 5 := by
              have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT2 5
              norm_num at h
              exact h
            have hT7 : 32 * T ^ 2 ≤ T ^ 7 := by
              calc
                32 * T ^ 2 ≤ T ^ 5 * T ^ 2 :=
                  mul_le_mul_of_nonneg_right hT5 (sq_nonneg T)
                _ = T ^ 7 := by ring
            nlinarith [sq_nonneg T]
      have hratio : ‖(1 - z) / z‖ ≤ 4 * T := by
        rw [norm_div]
        have hzOne : (1 : ℝ) ≤ ‖z‖ := le_of_not_ge hzsmall
        exact (div_le_iff₀ (norm_pos_iff.mpr hz0)).2 (by
          calc
            ‖1 - z‖ ≤ 4 * T := hreflectNorm
            _ ≤ 4 * T * ‖z‖ := by
              exact le_mul_of_one_le_right (by positivity) hzOne)
      have hgamma' := hgamma 1 (1 : DirichletCharacter ℂ 1) z
        (by linarith) hzleft
      have hgammaBound :
          ‖DirichletCharacter.gammaFactor
                (1 : DirichletCharacter ℂ 1)⁻¹ (1 - z) /
              DirichletCharacter.gammaFactor
                (1 : DirichletCharacter ℂ 1) z‖ ≤
            Cgamma * (3 * T) ^ 11 := by
        exact hgamma'.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by simpa [T] using hzheight) 11)
          hCgamma.le)
      have hinvOne : (1 : DirichletCharacter ℂ 1)⁻¹ = 1 := inv_one
      rw [hinvOne] at hgammaBound
      rw [hreflect, norm_mul, norm_mul]
      calc
        ‖(1 - z) / z‖ * ‖riemannZeta₁ (1 - z)‖ *
              ‖DirichletCharacter.gammaFactor
                  (1 : DirichletCharacter ℂ 1) (1 - z) /
                DirichletCharacter.gammaFactor
                  (1 : DirichletCharacter ℂ 1) z‖ ≤
            (4 * T) * T ^ 7 * (Cgamma * (3 * T) ^ 11) := by
          gcongr
        _ = (4 * Cgamma * 3 ^ 11) * T ^ 19 := by ring
        _ ≤ K * T ^ 19 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hT0 19)
        _ ≤ T ^ n * T ^ 19 :=
          mul_le_mul_of_nonneg_right hKpow (pow_nonneg hT0 19)
        _ = T ^ (n + 19) := by rw [pow_add]

theorem exists_nat_norm_riemannZeta₁_radiusFourSphere_le_exp_mul_center :
    ∃ A : ℕ, 1 ≤ A ∧
      ∀ (t : ℝ) (z : ℂ),
        z ∈ sphere ((2 : ℂ) + t * I) 4 →
          ‖riemannZeta₁ z‖ ≤
            Real.exp ((A : ℝ) * Real.log (|t| + 2)) *
              ‖riemannZeta₁ ((2 : ℂ) + t * I)‖ := by
  obtain ⟨E, hE, habsolute⟩ :=
    exists_nat_norm_riemannZeta₁_radiusFourSphere_le
  refine ⟨E + 2, by omega, ?_⟩
  intro t z hz
  let c : ℂ := (2 : ℂ) + t * I
  let T : ℝ := |t| + 2
  have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg t]
  have hTpos : 0 < T := zero_lt_two.trans_le hT2
  have hc1 : c ≠ 1 := by intro h; have := congrArg Complex.re h; simp [c] at this
  have hzeta : riemannZeta c ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp [c])
  have hcenter : riemannZeta₁ c = (c - 1) * riemannZeta c := by
    rw [riemannZeta_eq_inv_sub_mul hc1]
    field_simp
  have hcsubNorm : (1 : ℝ) ≤ ‖c - 1‖ := by
    rw [show c - 1 = (1 : ℂ) + t * I by dsimp [c]; ring]
    have hre := Complex.abs_re_le_norm ((1 : ℂ) + t * I)
    simpa using hre
  have hcsubInv : ‖(c - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hc1)) |>.2 hcsubNorm
  have hzetaInv : ‖(riemannZeta c)⁻¹‖ ≤ 3 := by
    have h := norm_inv_LFunction_two_add_mul_I_le_three
      (1 : DirichletCharacter ℂ 1) t
    simpa [DirichletCharacter.LFunction_modOne_eq, c] using h
  have hcenterInv : ‖(riemannZeta₁ c)⁻¹‖ ≤ 3 := by
    rw [hcenter, mul_inv_rev, norm_mul]
    nlinarith [mul_le_mul hcsubInv hzetaInv (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1)]
  have hcenterNe : riemannZeta₁ c ≠ 0 := by
    rw [hcenter]
    exact mul_ne_zero (sub_ne_zero.mpr hc1) hzeta
  have honeCenter : (1 : ℝ) ≤ 3 * ‖riemannZeta₁ c‖ := by
    calc
      (1 : ℝ) = ‖(riemannZeta₁ c)⁻¹ * riemannZeta₁ c‖ := by
        rw [inv_mul_cancel₀ hcenterNe, norm_one]
      _ = ‖(riemannZeta₁ c)⁻¹‖ * ‖riemannZeta₁ c‖ := norm_mul _ _
      _ ≤ 3 * ‖riemannZeta₁ c‖ :=
        mul_le_mul_of_nonneg_right hcenterInv (norm_nonneg _)
  have hTcenter : (1 : ℝ) ≤ T ^ 2 * ‖riemannZeta₁ c‖ := by
    exact honeCenter.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg T]) (norm_nonneg _))
  have habs : ‖riemannZeta₁ z‖ ≤ T ^ E := by
    simpa [T, c] using habsolute t z (by simpa [c] using hz)
  have hexp : Real.exp (((E + 2 : ℕ) : ℝ) * Real.log T) = T ^ (E + 2) := by
    rw [Real.exp_nat_mul, Real.exp_log hTpos]
  calc
    ‖riemannZeta₁ z‖ ≤ T ^ E := habs
    _ = T ^ E * 1 := by ring
    _ ≤ T ^ E * (T ^ 2 * ‖riemannZeta₁ c‖) :=
      mul_le_mul_of_nonneg_left hTcenter (pow_nonneg hTpos.le E)
    _ = T ^ (E + 2) * ‖riemannZeta₁ c‖ := by rw [pow_add]; ring
    _ = Real.exp (((E + 2 : ℕ) : ℝ) * Real.log T) *
        ‖riemannZeta₁ c‖ := by rw [hexp]
    _ = Real.exp (((E + 2 : ℕ) : ℝ) * Real.log (|t| + 2)) *
        ‖riemannZeta₁ ((2 : ℂ) + t * I)‖ := rfl

theorem exists_nat_finsum_divisor_LFunction_radiusSix_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ t : ℝ,
            ((∑ᶠ rho : ℂ,
                MeromorphicOn.divisor
                  (DirichletCharacter.LFunction chi)
                  (closedBall ((2 : ℂ) + t * I) 6) rho : ℤ) : ℝ) ≤
              2 * (A : ℝ) *
                Real.log ((q : ℝ) * (|t| + 2)) := by
  obtain ⟨A, hA, hgrowth⟩ :=
    exists_nat_norm_LFunction_radiusTwelveSphere_le_exp_mul_center
  refine ⟨A, hA, ?_⟩
  intro q _ hq chi hchi t
  let c : ℂ := (2 : ℂ) + t * I
  let B : ℝ := (q : ℝ) * (|t| + 2)
  let K : ℝ := (A : ℝ) * Real.log B
  let M : ℝ :=
    Real.exp K * ‖DirichletCharacter.LFunction chi c‖
  have hq2 : (2 : ℝ) ≤ q := by
    exact_mod_cast hq
  have hT2 : (2 : ℝ) ≤ |t| + 2 := by
    linarith [abs_nonneg t]
  have hB4 : (4 : ℝ) ≤ B := by
    dsimp [B]
    nlinarith
  have hBpos : 0 < B := zero_lt_four.trans_le hB4
  have hB1 : 1 ≤ B := by linarith
  have hc : DirichletCharacter.LFunction chi c ≠ 0 := by
    have hc_re : 1 < c.re := by simp [c]
    rw [DirichletCharacter.LFunction_eq_LSeries chi hc_re]
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re chi hc_re
  have hinv : ‖(DirichletCharacter.LFunction chi c)⁻¹‖ ≤ 3 := by
    simpa [c] using norm_inv_LFunction_two_add_mul_I_le_three chi t
  have hone_center :
      (1 : ℝ) ≤ 3 * ‖DirichletCharacter.LFunction chi c‖ := by
    calc
      (1 : ℝ) = ‖(DirichletCharacter.LFunction chi c)⁻¹ *
          DirichletCharacter.LFunction chi c‖ := by
        rw [inv_mul_cancel₀ hc, norm_one]
      _ = ‖(DirichletCharacter.LFunction chi c)⁻¹‖ *
          ‖DirichletCharacter.LFunction chi c‖ := norm_mul _ _
      _ ≤ 3 * ‖DirichletCharacter.LFunction chi c‖ :=
        mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
  have hBexp : B ≤ Real.exp K := by
    have hexp : Real.exp K = B ^ A := by
      dsimp [K]
      rw [Real.exp_nat_mul, Real.exp_log hBpos]
    rw [hexp]
    calc
      B = B ^ 1 := by ring
      _ ≤ B ^ A := pow_le_pow_right₀ hB1 (by omega)
  have hM : 1 ≤ M := by
    calc
      (1 : ℝ) ≤ 3 * ‖DirichletCharacter.LFunction chi c‖ :=
        hone_center
      _ ≤ B * ‖DirichletCharacter.LFunction chi c‖ := by
        gcongr
        linarith
      _ ≤ Real.exp K * ‖DirichletCharacter.LFunction chi c‖ :=
        mul_le_mul_of_nonneg_right hBexp (norm_nonneg _)
      _ = M := rfl
  have hf : AnalyticOnNhd ℂ
      (DirichletCharacter.LFunction chi) (closedBall c |(12 : ℝ)|) :=
    fun z _ =>
      (DirichletCharacter.differentiable_LFunction
        (character_ne_one_of_isPrimitive hq chi hchi)).analyticAt z
  have hbound : ∀ z ∈ sphere c |(12 : ℝ)|,
      ‖DirichletCharacter.LFunction chi z‖ ≤ M := by
    intro z hz
    simpa [M, K, B, c] using
      hgrowth q hq chi hchi t z (by simpa using hz)
  have hjensen := hf.sum_divisor_le
    (r := (6 : ℝ)) (R := (12 : ℝ)) (M := M)
    (by norm_num) (by norm_num) hM hc hbound
  rw [show |(6 : ℝ)| = 6 by norm_num] at hjensen
  norm_num at hjensen
  have hratio :
      M / ‖DirichletCharacter.LFunction chi c‖ = Real.exp K := by
    dsimp [M]
    exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hc)
  have hKnonneg : 0 ≤ K :=
    mul_nonneg (Nat.cast_nonneg A) (Real.log_nonneg hB1)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hquot : K / Real.log 2 ≤ 2 * K := by
    apply (div_le_iff₀ (lt_trans (by norm_num) hlog2)).2
    nlinarith
  calc
    ((∑ᶠ rho : ℂ,
        MeromorphicOn.divisor
          (DirichletCharacter.LFunction chi)
          (closedBall ((2 : ℂ) + t * I) 6) rho : ℤ) : ℝ) ≤
        Real.log (M / ‖DirichletCharacter.LFunction chi c‖) /
          Real.log 2 := by
            simpa [c] using hjensen
    _ = K / Real.log 2 := by rw [hratio, Real.log_exp]
    _ ≤ 2 * K := hquot
    _ = 2 * (A : ℝ) *
        Real.log ((q : ℝ) * (|t| + 2)) := by
      simp [K, B]
      ring

theorem exists_nat_finsum_divisor_riemannZeta₁_radiusThree_le :
    ∃ A : ℕ, 1 ≤ A ∧
      ∀ t : ℝ,
        ((∑ᶠ rho : ℂ,
            MeromorphicOn.divisor riemannZeta₁
              (closedBall ((2 : ℂ) + t * I) 3) rho : ℤ) : ℝ) ≤
          12 * (A : ℝ) * Real.log (|t| + 2) := by
  obtain ⟨A, hA, hgrowth⟩ :=
    exists_nat_norm_riemannZeta₁_radiusFourSphere_le_exp_mul_center
  refine ⟨A, hA, ?_⟩
  intro t
  let c : ℂ := (2 : ℂ) + t * I
  let T : ℝ := |t| + 2
  let K : ℝ := (A : ℝ) * Real.log T
  let M : ℝ := 3 * Real.exp K * ‖riemannZeta₁ c‖
  have hT2 : (2 : ℝ) ≤ T := by
    dsimp [T]
    linarith [abs_nonneg t]
  have hT1 : 1 ≤ T := by linarith
  have hc1 : c ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp [c] at hre
  have hzeta : riemannZeta c ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp [c])
  have hcenter : riemannZeta₁ c = (c - 1) * riemannZeta c := by
    rw [riemannZeta_eq_inv_sub_mul hc1]
    field_simp
  have hcsubNorm : (1 : ℝ) ≤ ‖c - 1‖ := by
    rw [show c - 1 = (1 : ℂ) + t * I by dsimp [c]; ring]
    have hre := Complex.abs_re_le_norm ((1 : ℂ) + t * I)
    simpa using hre
  have hcsubInv : ‖(c - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hc1)) |>.2
      hcsubNorm
  have hzetaInv : ‖(riemannZeta c)⁻¹‖ ≤ 3 := by
    have h := norm_inv_LFunction_two_add_mul_I_le_three
      (1 : DirichletCharacter ℂ 1) t
    simpa [DirichletCharacter.LFunction_modOne_eq, c] using h
  have hcenterInv : ‖(riemannZeta₁ c)⁻¹‖ ≤ 3 := by
    rw [hcenter, mul_inv_rev, norm_mul]
    nlinarith [mul_le_mul hcsubInv hzetaInv (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1)]
  have hc : riemannZeta₁ c ≠ 0 := by
    rw [hcenter]
    exact mul_ne_zero (sub_ne_zero.mpr hc1) hzeta
  have honeCenter : (1 : ℝ) ≤ 3 * ‖riemannZeta₁ c‖ := by
    calc
      (1 : ℝ) = ‖(riemannZeta₁ c)⁻¹ * riemannZeta₁ c‖ := by
        rw [inv_mul_cancel₀ hc, norm_one]
      _ = ‖(riemannZeta₁ c)⁻¹‖ * ‖riemannZeta₁ c‖ := norm_mul _ _
      _ ≤ 3 * ‖riemannZeta₁ c‖ :=
        mul_le_mul_of_nonneg_right hcenterInv (norm_nonneg _)
  have hKnonneg : 0 ≤ K :=
    mul_nonneg (Nat.cast_nonneg A) (Real.log_nonneg hT1)
  have hexp1 : 1 ≤ Real.exp K := by
    simpa using Real.exp_monotone hKnonneg
  have hthree : (3 : ℝ) ≤ 3 * Real.exp K := by nlinarith
  have hM : 1 ≤ M := by
    calc
      (1 : ℝ) ≤ 3 * ‖riemannZeta₁ c‖ := honeCenter
      _ ≤ (3 * Real.exp K) * ‖riemannZeta₁ c‖ :=
        mul_le_mul_of_nonneg_right hthree (norm_nonneg _)
      _ = M := by ring
  have hf : AnalyticOnNhd ℂ riemannZeta₁
      (closedBall c |(4 : ℝ)|) :=
    fun z _ => differentiable_riemannZeta₁.analyticAt z
  have hbound : ∀ z ∈ sphere c |(4 : ℝ)|,
      ‖riemannZeta₁ z‖ ≤ M := by
    intro z hz
    calc
      ‖riemannZeta₁ z‖ ≤ Real.exp K * ‖riemannZeta₁ c‖ := by
        simpa [K, T, c] using hgrowth t z (by simpa using hz)
      _ ≤ (3 * Real.exp K) * ‖riemannZeta₁ c‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        nlinarith [Real.exp_pos K]
      _ = M := by ring
  have hjensen := hf.sum_divisor_le
    (r := (3 : ℝ)) (R := (4 : ℝ)) (M := M)
    (by norm_num) (by norm_num) hM hc hbound
  rw [show |(3 : ℝ)| = 3 by norm_num] at hjensen
  norm_num at hjensen
  have hratio : M / ‖riemannZeta₁ c‖ = 3 * Real.exp K := by
    dsimp [M]
    exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hc)
  have hlogRatio :
      Real.log (M / ‖riemannZeta₁ c‖) = Real.log 3 + K := by
    rw [hratio, Real.log_mul (by norm_num : (3 : ℝ) ≠ 0)
      (Real.exp_ne_zero K), Real.log_exp]
  have hlog43 : (1 / 4 : ℝ) < Real.log ((4 : ℝ) / 3) := by
    rw [Real.log_div (by norm_num : (4 : ℝ) ≠ 0)
      (by norm_num : (3 : ℝ) ≠ 0), Real.log_four_eq]
    nlinarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  have hquot :
      (Real.log 3 + K) / Real.log ((4 : ℝ) / 3) ≤
        4 * (Real.log 3 + K) := by
    have hsum0 : 0 ≤ Real.log 3 + K :=
      add_nonneg (Real.log_nonneg (by norm_num)) hKnonneg
    apply (div_le_iff₀ (lt_trans (by norm_num) hlog43)).2
    nlinarith
  have hlog3 : Real.log 3 ≤ 2 * K := by
    have hlogT : Real.log 2 ≤ Real.log T :=
      Real.log_le_log (by norm_num) hT2
    have hlog2K : Real.log 2 ≤ K := by
      calc
        Real.log 2 ≤ Real.log T := hlogT
        _ ≤ (A : ℝ) * Real.log T := by
          have hlogT0 := Real.log_nonneg hT1
          have hAreal : (1 : ℝ) ≤ A := by exact_mod_cast hA
          nlinarith
        _ = K := rfl
    nlinarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  calc
    ((∑ᶠ rho : ℂ,
        MeromorphicOn.divisor riemannZeta₁
          (closedBall ((2 : ℂ) + t * I) 3) rho : ℤ) : ℝ) ≤
        Real.log (M / ‖riemannZeta₁ c‖) /
          Real.log ((4 : ℝ) / 3) := by
            simpa [c] using hjensen
    _ = (Real.log 3 + K) / Real.log ((4 : ℝ) / 3) := by
      rw [hlogRatio]
    _ ≤ 4 * (Real.log 3 + K) := hquot
    _ ≤ 12 * K := by nlinarith
    _ = 12 * (A : ℝ) * Real.log (|t| + 2) := by
      simp [K, T]
      ring

theorem one_le_riemannZetaHorizontalLogScale
    {T : ℝ} (hT : 2 ≤ T) :
    (1 : ℝ) ≤ Real.log (T + 2) := by
  have hscale : (4 : ℝ) ≤ T + 2 := by linarith
  have hlogFour : (1 : ℝ) < Real.log 4 := by
    rw [Real.log_four_eq]
    nlinarith [Real.log_two_gt_d9]
  exact hlogFour.le.trans (Real.log_le_log (by norm_num) hscale)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric

theorem cast_ncard_support_le_finsum
    {α : Type*} (f : α → ℤ) (hf : (Function.support f).Finite)
    (hone : ∀ x ∈ Function.support f, 1 ≤ f x) :
    ((Function.support f).ncard : ℝ) ≤
      ((∑ᶠ x : α, f x : ℤ) : ℝ) := by
  rw [Set.ncard_eq_toFinset_card _ hf, finsum_eq_sum f hf]
  have hb := Finset.card_nsmul_le_sum hf.toFinset f (1 : ℤ)
    (fun x hx => hone x (hf.mem_toFinset.mp hx))
  simpa only [nsmul_eq_mul, mul_one, Int.cast_natCast] using
    (Int.cast_le (R := ℝ)).mpr hb

theorem cast_ncard_support_divisor_le_finsum
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 → E} {K : Set 𝕜}
    (hf : AnalyticOnNhd 𝕜 f K) (hK : IsCompact K) :
    ((MeromorphicOn.divisor f K).support.ncard : ℝ) ≤
      ((∑ᶠ z : 𝕜, MeromorphicOn.divisor f K z : ℤ) : ℝ) := by
  refine cast_ncard_support_le_finsum _
    (hf.meromorphicOn.divisor_support_finite_of_subset hK Set.Subset.rfl) ?_
  intro z hz
  have hnonneg : 0 ≤ MeromorphicOn.divisor f K z :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf z
  have hne : MeromorphicOn.divisor f K z ≠ 0 := Function.mem_support.mp hz
  omega

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set

theorem exists_nat_ncard_support_divisor_LFunction_radiusSix_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ t : ℝ,
            ((MeromorphicOn.divisor
                (DirichletCharacter.LFunction chi)
                (closedBall ((2 : ℂ) + t * I) 6)).support.ncard : ℝ) ≤
              2 * (A : ℝ) *
                Real.log ((q : ℝ) * (|t| + 2)) := by
  obtain ⟨A, hA, hmass⟩ :=
    exists_nat_finsum_divisor_LFunction_radiusSix_le
  refine ⟨A, hA, ?_⟩
  intro q _ hq chi hchi t
  let U : Set ℂ := closedBall ((2 : ℂ) + t * I) 6
  have hchiOne : chi ≠ 1 := character_ne_one_of_isPrimitive hq chi hchi
  have hanalytic : AnalyticOnNhd ℂ
      (DirichletCharacter.LFunction chi) U :=
    fun z _ =>
      (DirichletCharacter.differentiable_LFunction hchiOne).analyticAt z
  calc
    ((MeromorphicOn.divisor
        (DirichletCharacter.LFunction chi)
        (closedBall ((2 : ℂ) + t * I) 6)).support.ncard : ℝ) ≤
      ((∑ᶠ rho : ℂ,
        MeromorphicOn.divisor (DirichletCharacter.LFunction chi) U rho : ℤ) : ℝ) := by
      simpa [U] using cast_ncard_support_divisor_le_finsum hanalytic
        (isCompact_closedBall ((2 : ℂ) + t * I) 6)
    _ ≤ 2 * (A : ℝ) * Real.log ((q : ℝ) * (|t| + 2)) := by
      simpa [U] using hmass q hq chi hchi t

theorem exists_nat_ncard_support_divisor_riemannZeta₁_radiusThree_le :
    ∃ A : ℕ, 1 ≤ A ∧
      ∀ t : ℝ,
        ((MeromorphicOn.divisor riemannZeta₁
            (closedBall ((2 : ℂ) + t * I) 3)).support.ncard : ℝ) ≤
          12 * (A : ℝ) * Real.log (|t| + 2) := by
  obtain ⟨A, hA, hmass⟩ :=
    exists_nat_finsum_divisor_riemannZeta₁_radiusThree_le
  refine ⟨A, hA, ?_⟩
  intro t
  let U : Set ℂ := closedBall ((2 : ℂ) + t * I) 3
  have hanalytic : AnalyticOnNhd ℂ riemannZeta₁ U :=
    fun z _ => differentiable_riemannZeta₁.analyticAt z
  calc
    ((MeromorphicOn.divisor riemannZeta₁
        (closedBall ((2 : ℂ) + t * I) 3)).support.ncard : ℝ) ≤
      ((∑ᶠ rho : ℂ,
        MeromorphicOn.divisor riemannZeta₁ U rho : ℤ) : ℝ) := by
      simpa [U] using cast_ncard_support_divisor_le_finsum hanalytic
        (isCompact_closedBall ((2 : ℂ) + t * I) 3)
    _ ≤ 12 * (A : ℝ) * Real.log (|t| + 2) := by
      simpa [U] using hmass t

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex

theorem three_fourths_le_norm_inducingEulerFactor_center
    {d : ℕ} (psi : DirichletCharacter ℂ d)
    (p : ℕ) (hp : p.Prime) (t : ℝ) :
    (3 / 4 : ℝ) ≤
      ‖(1 : ℂ) - psi p * (p : ℂ) ^
        (-((2 : ℂ) + t * I))‖ := by
  let w : ℂ := psi p * (p : ℂ) ^ (-((2 : ℂ) + t * I))
  change (3 / 4 : ℝ) ≤ ‖(1 : ℂ) - w‖
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpow : (p : ℝ) ^ (-2 : ℝ) ≤ (1 / 4 : ℝ) := by
    calc
      (p : ℝ) ^ (-2 : ℝ) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
      _ = (1 / 4 : ℝ) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_two]
        norm_num
  have hterm : ‖w‖ ≤ (1 / 4 : ℝ) := by
    dsimp only [w]
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
    calc
      ‖psi p‖ * (p : ℝ) ^ (-((2 : ℂ) + t * I).re) ≤
          1 * (p : ℝ) ^ (-((2 : ℂ) + t * I).re) :=
        mul_le_mul_of_nonneg_right (psi.norm_le_one p)
          (Real.rpow_nonneg (Nat.cast_nonneg p) _)
      _ = (p : ℝ) ^ (-2 : ℝ) := by simp
      _ ≤ (1 / 4 : ℝ) := hpow
  have hreverse : (1 : ℝ) - ‖w‖ ≤ ‖(1 : ℂ) - w‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) w
  linarith

theorem norm_inducingEulerFactor_sphere_le_cube_mul_center
    {d : ℕ} (psi : DirichletCharacter ℂ d)
    (p : ℕ) (hp : p.Prime) (t : ℝ) {z : ℂ}
    (hz : z ∈ sphere ((2 : ℂ) + t * I) 4) :
    ‖(1 : ℂ) - psi p * (p : ℂ) ^ (-z)‖ ≤
      (p : ℝ) ^ 3 *
        ‖(1 : ℂ) - psi p * (p : ℂ) ^
          (-((2 : ℂ) + t * I))‖ := by
  let c : ℂ := (2 : ℂ) + t * I
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) ≤ p := one_le_two.trans hp2
  have hreAbs : |z.re - 2| ≤ 4 := by
    calc
      |z.re - 2| = |(z - c).re| := by simp [c]
      _ ≤ ‖z - c‖ := Complex.abs_re_le_norm _
      _ = dist z c := by rw [Complex.dist_eq]
      _ = 4 := mem_sphere.mp hz
  have hzre : -2 ≤ z.re := by
    have hneg := neg_abs_le (z.re - 2)
    linarith
  have hpow : (p : ℝ) ^ (-z.re) ≤ (p : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hterm : ‖psi p * (p : ℂ) ^ (-z)‖ ≤ (p : ℝ) ^ 2 := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
    calc
      ‖psi p‖ * (p : ℝ) ^ (-z.re) ≤
          1 * (p : ℝ) ^ (-z.re) :=
        mul_le_mul_of_nonneg_right (psi.norm_le_one p)
          (Real.rpow_nonneg (Nat.cast_nonneg p) _)
      _ ≤ (p : ℝ) ^ (2 : ℝ) := by simpa using hpow
      _ = (p : ℝ) ^ 2 := Real.rpow_two _
  have hpSq4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  have hpoly : (1 : ℝ) + (p : ℝ) ^ 2 ≤
      (3 / 4 : ℝ) * (p : ℝ) ^ 3 := by
    calc
      (1 : ℝ) + (p : ℝ) ^ 2 ≤ (5 / 4 : ℝ) * (p : ℝ) ^ 2 := by
        nlinarith
      _ ≤ ((3 / 4 : ℝ) * (p : ℝ)) * (p : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = (3 / 4 : ℝ) * (p : ℝ) ^ 3 := by ring
  have hcenter := three_fourths_le_norm_inducingEulerFactor_center
    psi p hp t
  calc
    ‖(1 : ℂ) - psi p * (p : ℂ) ^ (-z)‖ ≤
        ‖(1 : ℂ)‖ + ‖psi p * (p : ℂ) ^ (-z)‖ := norm_sub_le _ _
    _ ≤ (1 : ℝ) + (p : ℝ) ^ 2 := by
      norm_num
      simpa [norm_mul] using hterm
    _ ≤ (3 / 4 : ℝ) * (p : ℝ) ^ 3 := hpoly
    _ ≤ (p : ℝ) ^ 3 *
        ‖(1 : ℂ) - psi p * (p : ℂ) ^
          (-((2 : ℂ) + t * I))‖ := by
      simpa [mul_comm] using
        mul_le_mul_of_nonneg_left hcenter (pow_nonneg (Nat.cast_nonneg p) 3)

theorem finsum_divisor_inducingEulerProduct_radiusThree_le
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (t : ℝ) :
    ((∑ᶠ rho : ℂ,
        MeromorphicOn.divisor (inducingEulerProduct chi)
          (closedBall ((2 : ℂ) + t * I) 3) rho : ℤ) : ℝ) ≤
      12 * Real.log (q : ℝ) := by
  let c : ℂ := (2 : ℂ) + t * I
  let Q : ℝ := ∏ p ∈ q.primeFactors, (p : ℝ) ^ 3
  let M : ℝ := Q * ‖inducingEulerProduct chi c‖
  have hc : inducingEulerProduct chi c ≠ 0 := by
    apply inducingEulerProduct_ne_zero_of_re_pos chi
    simp [c]
  have hM_eq : M = ∏ p ∈ q.primeFactors,
      (p : ℝ) ^ 3 *
        ‖(1 : ℂ) - chi.primitiveCharacter p *
          (p : ℂ) ^ (-c)‖ := by
    simp only [M, Q, inducingEulerProduct, norm_prod]
    rw [Finset.prod_mul_distrib]
  have hM : 1 ≤ M := by
    rw [hM_eq]
    apply Finset.one_le_prod
    intro p hp
    have hpPrime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpPrime.two_le
    have hp3 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hp2 3
      norm_num at h ⊢
      exact h
    have hcenter : (3 / 4 : ℝ) ≤
        ‖(1 : ℂ) - chi.primitiveCharacter p *
          (p : ℂ) ^ (-c)‖ := by
      simpa [c] using three_fourths_le_norm_inducingEulerFactor_center
        chi.primitiveCharacter p hpPrime t
    have hmul := mul_le_mul hp3 hcenter
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 3)
    nlinarith
  have hf : AnalyticOnNhd ℂ (inducingEulerProduct chi)
      (closedBall c |(4 : ℝ)|) :=
    fun z _ => (differentiable_inducingEulerProduct chi).analyticAt z
  have hbound : ∀ z ∈ sphere c |(4 : ℝ)|,
      ‖inducingEulerProduct chi z‖ ≤ M := by
    intro z hz
    rw [hM_eq]
    simp only [inducingEulerProduct, norm_prod]
    apply Finset.prod_le_prod
    · intro p hp
      exact norm_nonneg _
    · intro p hp
      exact norm_inducingEulerFactor_sphere_le_cube_mul_center
        chi.primitiveCharacter p (Nat.prime_of_mem_primeFactors hp) t
          (by simpa [c] using hz)
  have hjensen := hf.sum_divisor_le
    (r := (3 : ℝ)) (R := (4 : ℝ)) (M := M)
    (by norm_num) (by norm_num) hM hc hbound
  rw [show |(3 : ℝ)| = 3 by norm_num] at hjensen
  norm_num at hjensen
  have hratio : M / ‖inducingEulerProduct chi c‖ = Q := by
    dsimp [M]
    exact mul_div_cancel_right₀ Q (norm_ne_zero_iff.mpr hc)
  let S : ℝ := ∑ p ∈ q.primeFactors, Real.log p
  have hSnonneg : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg fun p hp =>
      Real.log_nonneg (by exact_mod_cast
        (Nat.prime_of_mem_primeFactors hp).one_le)
  have hlogQ : Real.log Q = 3 * S := by
    dsimp [Q, S]
    rw [Finset.prod_pow, Real.log_pow, Real.log_prod]
    · ring
    · intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hSle : S ≤ Real.log (q : ℝ) := by
    let P : ℕ := ∏ p ∈ q.primeFactors, p
    have hPpos : 0 < P := by
      dsimp [P]
      exact Finset.prod_pos fun p hp =>
        (Nat.prime_of_mem_primeFactors hp).pos
    have hPle : P ≤ q :=
      Nat.le_of_dvd (NeZero.pos q)
        (by simpa [P] using Nat.prod_primeFactors_dvd q)
    have hcast : (P : ℝ) =
        ∏ p ∈ q.primeFactors, (p : ℝ) := by
      simp [P]
    have hlogProd :
        Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) = S := by
      dsimp [S]
      rw [Real.log_prod]
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [← hlogProd, ← hcast]
    exact Real.log_le_log (by exact_mod_cast hPpos)
      (by exact_mod_cast hPle)
  have hlogQnonneg : 0 ≤ Real.log Q := by
    rw [hlogQ]
    positivity
  have hlog43 : (1 / 4 : ℝ) < Real.log ((4 : ℝ) / 3) := by
    rw [Real.log_div (by norm_num : (4 : ℝ) ≠ 0)
      (by norm_num : (3 : ℝ) ≠ 0), Real.log_four_eq]
    nlinarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  have hquot :
      Real.log Q / Real.log ((4 : ℝ) / 3) ≤ 4 * Real.log Q := by
    apply (div_le_iff₀ (lt_trans (by norm_num) hlog43)).2
    nlinarith
  calc
    ((∑ᶠ rho : ℂ,
        MeromorphicOn.divisor (inducingEulerProduct chi)
          (closedBall ((2 : ℂ) + t * I) 3) rho : ℤ) : ℝ) ≤
        Real.log (M / ‖inducingEulerProduct chi c‖) /
          Real.log ((4 : ℝ) / 3) := by
      simpa [c] using hjensen
    _ = Real.log Q / Real.log ((4 : ℝ) / 3) := by rw [hratio]
    _ ≤ 4 * Real.log Q := hquot
    _ = 12 * S := by rw [hlogQ]; ring
    _ ≤ 12 * Real.log (q : ℝ) := by linarith

theorem ncard_support_divisor_inducingEulerProduct_radiusThree_le
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (t : ℝ) :
    ((MeromorphicOn.divisor (inducingEulerProduct chi)
        (closedBall ((2 : ℂ) + t * I) 3)).support.ncard : ℝ) ≤
      12 * Real.log (q : ℝ) := by
  let K : Set ℂ := closedBall ((2 : ℂ) + t * I) 3
  have hanalytic : AnalyticOnNhd ℂ (inducingEulerProduct chi) K :=
    fun z _ => (differentiable_inducingEulerProduct chi).analyticAt z
  calc
    ((MeromorphicOn.divisor (inducingEulerProduct chi)
        (closedBall ((2 : ℂ) + t * I) 3)).support.ncard : ℝ) ≤
        ((∑ᶠ z : ℂ,
          MeromorphicOn.divisor (inducingEulerProduct chi) K z : ℤ) : ℝ) := by
      simpa [K] using cast_ncard_support_divisor_le_finsum hanalytic
        (isCompact_closedBall ((2 : ℂ) + t * I) 3)
    _ ≤ 12 * Real.log (q : ℝ) := by
      simpa [K] using
        finsum_divisor_inducingEulerProduct_radiusThree_le chi t

theorem divisor_LFunction_radiusSix_apply
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (t : ℝ) (rho : ℂ) :
    MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
        (closedBall ((2 : ℂ) + t * I) 6) rho =
      ((if dist rho ((2 : ℂ) + t * I) ≤ 6 then
          analyticOrderNatAt (DirichletCharacter.LFunction chi) rho
        else 0 : ℕ) : ℤ) := by
  have hchi_ne := character_ne_one_of_isPrimitive hq chi hchi
  by_cases hrho : dist rho ((2 : ℂ) + t * I) ≤ 6
  · rw [if_pos hrho,
      divisor_LFunction_apply_eq_analyticOrderNatAt hchi_ne
        (mem_closedBall.mpr hrho)]
  · rw [if_neg hrho,
      Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _
        (by simpa [mem_closedBall] using hrho)]
    norm_cast

theorem finsum_divisor_LFunction_radiusSix_eq
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (t : ℝ) (s : ℂ) :
    (∑ᶠ rho : ℂ,
        ((MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
          (closedBall ((2 : ℂ) + t * I) 6)) rho : ℂ) / (s - rho)) =
      ∑ᶠ rho : ℂ,
        ((if dist rho ((2 : ℂ) + t * I) ≤ 6 then
            analyticOrderNatAt (DirichletCharacter.LFunction chi) rho
          else 0 : ℕ) : ℂ) / (s - rho) := by
  apply finsum_congr
  intro rho
  rw [divisor_LFunction_radiusSix_apply hq chi hchi t rho]
  norm_cast

theorem LFunction_zero_re_lt_one_of_isPrimitive
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    {rho : ℂ} (hzero : DirichletCharacter.LFunction chi rho = 0) :
    rho.re < 1 := by
  by_contra hrho
  exact (chi.LFunction_ne_zero_of_one_le_re
    (.inl (character_ne_one_of_isPrimitive hq chi hchi))
    (le_of_not_gt hrho)) hzero

theorem mem_support_divisor_inducingEulerProduct_iff
    {q : ℕ}
    (chi : DirichletCharacter ℂ q) {U : Set ℂ} {s : ℂ} (hsU : s ∈ U) :
    s ∈ (MeromorphicOn.divisor (inducingEulerProduct chi) U).support ↔
      inducingEulerProduct chi s = 0 := by
  have hA : AnalyticOnNhd ℂ (inducingEulerProduct chi) U :=
    fun z _ => (differentiable_inducingEulerProduct chi).analyticAt z
  have htop : analyticOrderAt (inducingEulerProduct chi) s ≠ ⊤ := by
    rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s
      (fun z => (differentiable_inducingEulerProduct chi).analyticAt z)]
    intro hzeroFunction
    have hzeroTwo : inducingEulerProduct chi (2 : ℂ) = 0 := by
      rw [hzeroFunction]
      rfl
    exact (inducingEulerProduct_ne_zero_of_re_pos chi (by norm_num)) hzeroTwo
  rw [Function.mem_support,
    MeromorphicOn.AnalyticOnNhd.divisor_apply hA hsU]
  lift analyticOrderAt (inducingEulerProduct chi) s to ℕ using htop
    with n hn
  simp only [ENat.map_coe, WithTop.untop₀_coe]
  constructor
  · intro hnInt
    have hnNat : n ≠ 0 := by exact_mod_cast hnInt
    have horder : analyticOrderAt (inducingEulerProduct chi) s ≠ 0 := by
      rw [← hn]
      exact_mod_cast hnNat
    exact ((differentiable_inducingEulerProduct chi).analyticAt s
      |>.analyticOrderAt_ne_zero).mp horder
  · intro hzero
    have horder : analyticOrderAt (inducingEulerProduct chi) s ≠ 0 :=
      ((differentiable_inducingEulerProduct chi).analyticAt s
        |>.analyticOrderAt_ne_zero).mpr hzero
    rw [← hn] at horder
    exact_mod_cast horder

theorem inducingEulerProduct_ordinate_injective :
    Function.Injective (fun gamma : ℝ => (gamma : ℂ) * I) := by
  intro gamma delta h
  have him := congrArg Complex.im h
  simpa using him

theorem inducingEulerProductZeroOrdinates_mapsTo_divisorSupport
    {q : ℕ}
    (chi : DirichletCharacter ℂ q) (t : ℝ) :
    Set.MapsTo (fun gamma : ℝ => (gamma : ℂ) * I)
      (({pntOrdinate |
          inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
            |pntOrdinate - (t)| ≤ 1}))
      (MeromorphicOn.divisor (inducingEulerProduct chi)
        (closedBall ((2 : ℂ) + t * I) 3)).support := by
  intro gamma hgamma
  rcases hgamma with ⟨hzero, hheight⟩
  have hmem : (gamma : ℂ) * I ∈ closedBall ((2 : ℂ) + t * I) 3 :=
    inducingEulerProduct_zero_mem_closedBall_radiusThree chi t hzero
      (by simpa using hheight)
  exact (mem_support_divisor_inducingEulerProduct_iff chi hmem).2 hzero

theorem support_divisor_inducingEulerProduct_radiusThree_finite
    {q : ℕ}
    (chi : DirichletCharacter ℂ q) (t : ℝ) :
    (MeromorphicOn.divisor (inducingEulerProduct chi)
      (closedBall ((2 : ℂ) + t * I) 3)).support.Finite := by
  have hA : AnalyticOnNhd ℂ (inducingEulerProduct chi)
      (closedBall ((2 : ℂ) + t * I) 3) :=
    fun z _ => (differentiable_inducingEulerProduct chi).analyticAt z
  exact hA.meromorphicOn.divisor_support_finite_of_subset
    (isCompact_closedBall ((2 : ℂ) + t * I) 3) Set.Subset.rfl

theorem inducingEulerProductZeroOrdinatesInUnitWindow_finite
    {q : ℕ}
    (chi : DirichletCharacter ℂ q) (t : ℝ) :
    (({pntOrdinate : ℝ |
        inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
          |pntOrdinate - (t)| ≤ 1})).Finite :=
  Set.Finite.of_injOn
    (inducingEulerProductZeroOrdinates_mapsTo_divisorSupport chi t)
    inducingEulerProduct_ordinate_injective.injOn
    (support_divisor_inducingEulerProduct_radiusThree_finite chi t)

theorem ncard_inducingEulerProductZeroOrdinatesInUnitWindow_le
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (t : ℝ) :
    ((({pntOrdinate : ℝ |
         inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
           |pntOrdinate - (t)| ≤ 1})).ncard : ℝ) ≤
      12 * Real.log (q : ℝ) := by
  have hnat :
      (({pntOrdinate : ℝ |
          inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
            |pntOrdinate - (t)| ≤ 1})).ncard ≤
        (MeromorphicOn.divisor (inducingEulerProduct chi)
          (closedBall ((2 : ℂ) + t * I) 3)).support.ncard :=
    Set.ncard_le_ncard_of_injOn
      (fun gamma : ℝ => (gamma : ℂ) * I)
      (inducingEulerProductZeroOrdinates_mapsTo_divisorSupport chi t)
      inducingEulerProduct_ordinate_injective.injOn
      (support_divisor_inducingEulerProduct_radiusThree_finite chi t)
  have hreal :
      ((({pntOrdinate : ℝ |
           inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
             |pntOrdinate - (t)| ≤ 1})).ncard : ℝ) ≤
        ((MeromorphicOn.divisor (inducingEulerProduct chi)
          (closedBall ((2 : ℂ) + t * I) 3)).support.ncard : ℝ) := by
    exact_mod_cast hnat
  exact hreal.trans
    (ncard_support_divisor_inducingEulerProduct_radiusThree_le chi t)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set
attribute [local instance] inducingEulerProductConductorNeZero

noncomputable local instance characterDecidableEq (q : ℕ) :
    DecidableEq (DirichletCharacter ℂ q) :=
  Classical.decEq _

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set
attribute [local instance] inducingEulerProductConductorNeZero
attribute [local instance] characterDecidableEq

theorem characterBaseDivisorOrdinatesInLocalDisk_finite
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (t : ℝ) :
    ((if (chi) = 1 then
        Complex.im ''
          (MeromorphicOn.divisor riemannZeta₁
            (closedBall ((2 : ℂ) + (t) * I) 3)).support
      else
        Complex.im ''
          (MeromorphicOn.divisor
            (DirichletCharacter.LFunction (chi).primitiveCharacter)
            (closedBall ((2 : ℂ) + (t) * I) 6)).support)).Finite := by
  split_ifs with hchi
  · apply Set.Finite.image
    have hA : AnalyticOnNhd ℂ riemannZeta₁
        (closedBall ((2 : ℂ) + t * I) 3) :=
      fun z _ => differentiable_riemannZeta₁.analyticAt z
    exact hA.meromorphicOn.divisor_support_finite_of_subset
      (isCompact_closedBall ((2 : ℂ) + t * I) 3) Set.Subset.rfl
  · exact Set.Finite.image Complex.im
      (divisor_LFunction_closedBall_support_finite
        (primitiveCharacter_ne_one_of_ne_one chi hchi)
        ((2 : ℂ) + t * I) 6)

theorem dirichletLocalBadOrdinates_finite
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (t : ℝ) :
    (((if (chi) = 1 then
         Complex.im ''
           (MeromorphicOn.divisor riemannZeta₁
             (closedBall ((2 : ℂ) + (t) * I) 3)).support
       else
         Complex.im ''
           (MeromorphicOn.divisor
             (DirichletCharacter.LFunction (chi).primitiveCharacter)
             (closedBall ((2 : ℂ) + (t) * I) 6)).support) ∪
        ({pntOrdinate |
           inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
             |pntOrdinate - (t)| ≤ 1}))).Finite :=
  (characterBaseDivisorOrdinatesInLocalDisk_finite chi t).union
    (inducingEulerProductZeroOrdinatesInUnitWindow_finite chi t)

theorem cast_ncard_union_le (s t : Set ℝ) :
    ((s ∪ t).ncard : ℝ) ≤ (s.ncard : ℝ) + (t.ncard : ℝ) := by
  exact_mod_cast Set.ncard_union_le s t

theorem log_midpoint_scale_le_two_mul
    {q : ℕ} [NeZero q]
    (r : ℝ) (hr : 0 < r) (hrq : r ≤ (q : ℝ))
    (T : ℝ) (hT : 2 ≤ T) :
    Real.log (r * (|T + 1 / 2| + 2)) ≤
      2 * Real.log ((q : ℝ) * (T + 2)) := by
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) ≤ q :=
    (show (0 : ℝ) ≤ 1 by norm_num).trans hq
  have hm : 0 ≤ T + 1 / 2 := by linarith
  have harg : 0 < r * (|T + 1 / 2| + 2) := by positivity
  have hle : r * (|T + 1 / 2| + 2) ≤
      ((q : ℝ) * (T + 2)) ^ 2 := by
    rw [abs_of_nonneg hm]
    have hmid : T + 1 / 2 + 2 ≤ (T + 2) ^ 2 := by
      nlinarith [sq_nonneg T]
    have hqq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
      nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq)]
    calc
      r * (T + 1 / 2 + 2) ≤ (q : ℝ) * (T + 1 / 2 + 2) :=
        mul_le_mul_of_nonneg_right hrq (by linarith)
      _ ≤ (q : ℝ) * (T + 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hmid hq0
      _ ≤ (q : ℝ) ^ 2 * (T + 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hqq (sq_nonneg (T + 2))
      _ = ((q : ℝ) * (T + 2)) ^ 2 := by ring
  calc
    Real.log (r * (|T + 1 / 2| + 2)) ≤
        Real.log (((q : ℝ) * (T + 2)) ^ 2) :=
      Real.log_le_log harg hle
    _ = 2 * Real.log ((q : ℝ) * (T + 2)) := by
      rw [Real.log_pow]
      norm_num

theorem log_level_le_log_heightScale
    {q : ℕ} [NeZero q]
    (T : ℝ) (hT : 2 ≤ T) :
    Real.log (q : ℝ) ≤ Real.log ((q : ℝ) * (T + 2)) := by
  have hq : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  apply Real.log_le_log hq
  nlinarith [mul_nonneg hq.le (show 0 ≤ T + 1 by linarith)]

theorem cast_ncard_localBadOrdinates_le
    {AL AZ A : ℕ}
    (hAL : 37 ≤ AL)
    (hprimitive :
      ∀ (d : ℕ) [NeZero d], 1 < d →
        ∀ (psi : DirichletCharacter ℂ d), psi.IsPrimitive →
          ∀ t : ℝ,
            ((MeromorphicOn.divisor
                (DirichletCharacter.LFunction psi)
                (closedBall ((2 : ℂ) + t * I) 6)).support.ncard : ℝ) ≤
              2 * (AL : ℝ) *
                Real.log ((d : ℝ) * (|t| + 2)))
    (hzeta :
      ∀ t : ℝ,
        ((MeromorphicOn.divisor riemannZeta₁
            (closedBall ((2 : ℂ) + t * I) 3)).support.ncard : ℝ) ≤
          12 * (AZ : ℝ) * Real.log (|t| + 2))
    (hALA : AL ≤ A) (hAZA : AZ ≤ A)
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (T t : ℝ)
    (hT : 2 ≤ T) (ht : |t| = T + 1 / 2) :
    ((((if (chi) = 1 then
          Complex.im ''
            (MeromorphicOn.divisor riemannZeta₁
              (closedBall ((2 : ℂ) + (t) * I) 3)).support
        else
          Complex.im ''
            (MeromorphicOn.divisor
              (DirichletCharacter.LFunction (chi).primitiveCharacter)
              (closedBall ((2 : ℂ) + (t) * I) 6)).support) ∪
         ({pntOrdinate |
            inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
              |pntOrdinate - (t)| ≤ 1}))).ncard : ℝ) ≤
      36 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by
  let L := Real.log ((q : ℝ) * (T + 2))
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hLpos : 0 < L := by
    apply Real.log_pos
    nlinarith [mul_le_mul_of_nonneg_left
      (show (4 : ℝ) ≤ T + 2 by linarith) (show (0 : ℝ) ≤ q by positivity)]
  have hAone : 1 ≤ A := hAL.trans hALA |>.trans' (by omega)
  have hproduct :
      ((({pntOrdinate : ℝ |
           inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
             |pntOrdinate - (t)| ≤ 1})).ncard : ℝ) ≤
        12 * (A : ℝ) * L := by
    calc
      ((({pntOrdinate : ℝ |
           inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
             |pntOrdinate - (t)| ≤ 1})).ncard : ℝ) ≤
          12 * Real.log (q : ℝ) :=
        ncard_inducingEulerProductZeroOrdinatesInUnitWindow_le chi t
      _ ≤ 12 * L := by
        exact mul_le_mul_of_nonneg_left
          (log_level_le_log_heightScale T hT) (by norm_num)
      _ ≤ 12 * (A : ℝ) * L := by
        have hAreal : (1 : ℝ) ≤ A := by exact_mod_cast hAone
        nlinarith [mul_le_mul_of_nonneg_right hAreal hLpos.le]
  have hbase :
      (((if (chi) = 1 then
           Complex.im ''
             (MeromorphicOn.divisor riemannZeta₁
               (closedBall ((2 : ℂ) + (t) * I) 3)).support
         else
           Complex.im ''
             (MeromorphicOn.divisor
               (DirichletCharacter.LFunction (chi).primitiveCharacter)
               (closedBall ((2 : ℂ) + (t) * I) 6)).support)).ncard : ℝ) ≤
        24 * (A : ℝ) * L := by
    split_ifs with hchi
    · let S := (MeromorphicOn.divisor riemannZeta₁
          (closedBall ((2 : ℂ) + t * I) 3)).support
      have hSfinite : S.Finite := by
        have hAnalytic : AnalyticOnNhd ℂ riemannZeta₁
            (closedBall ((2 : ℂ) + t * I) 3) :=
          fun z _ => differentiable_riemannZeta₁.analyticAt z
        exact hAnalytic.meromorphicOn.divisor_support_finite_of_subset
          (isCompact_closedBall ((2 : ℂ) + t * I) 3) Set.Subset.rfl
      have himage : ((Complex.im '' S).ncard : ℝ) ≤ (S.ncard : ℝ) := by
        exact_mod_cast Set.ncard_image_le hSfinite
      have hlog : Real.log (|t| + 2) ≤ 2 * L := by
        rw [ht]
        have hscale :=
          log_midpoint_scale_le_two_mul (q := q) 1 (by norm_num) hq T hT
        rw [abs_of_nonneg (show 0 ≤ T + 1 / 2 by linarith)] at hscale
        simpa [L] using hscale
      have hAZreal : (AZ : ℝ) ≤ A := by exact_mod_cast hAZA
      calc
        ((Complex.im '' S).ncard : ℝ) ≤ (S.ncard : ℝ) := himage
        _ ≤ 12 * (AZ : ℝ) * Real.log (|t| + 2) := by
          simpa [S] using hzeta t
        _ ≤ 24 * (A : ℝ) * L := by
          have hlogNonneg : 0 ≤ Real.log (|t| + 2) := by
            apply Real.log_nonneg
            linarith [abs_nonneg t]
          nlinarith [mul_le_mul hAZreal hlog hlogNonneg
            (by positivity : (0 : ℝ) ≤ A)]
    · let d := chi.conductor
      let : NeZero d := ⟨chi.conductor_ne_zero⟩
      have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
      have hdne : d ≠ 1 := by
        intro hd
        exact hchi (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hd)
      have hd : 1 < d := by omega
      let S := (MeromorphicOn.divisor
          (DirichletCharacter.LFunction chi.primitiveCharacter)
          (closedBall ((2 : ℂ) + t * I) 6)).support
      have hpsi : chi.primitiveCharacter ≠ 1 :=
        primitiveCharacter_ne_one_of_ne_one chi hchi
      have hSfinite : S.Finite := by
        simpa [S] using divisor_LFunction_closedBall_support_finite hpsi
          ((2 : ℂ) + t * I) 6
      have himage : ((Complex.im '' S).ncard : ℝ) ≤ (S.ncard : ℝ) := by
        exact_mod_cast Set.ncard_image_le hSfinite
      have hdqNat : d ≤ q :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q))
          chi.conductor_dvd_level
      have hdq : (d : ℝ) ≤ q := by exact_mod_cast hdqNat
      have hlog : Real.log ((d : ℝ) * (|t| + 2)) ≤ 2 * L := by
        rw [ht]
        have hscale := log_midpoint_scale_le_two_mul (q := q)
          (d : ℝ) (by exact_mod_cast hdpos) hdq T hT
        rw [abs_of_nonneg (show 0 ≤ T + 1 / 2 by linarith)] at hscale
        simpa [L] using hscale
      have hALreal : (AL : ℝ) ≤ A := by exact_mod_cast hALA
      calc
        ((Complex.im '' S).ncard : ℝ) ≤ (S.ncard : ℝ) := himage
        _ ≤ 2 * (AL : ℝ) * Real.log ((d : ℝ) * (|t| + 2)) := by
          simpa [S, d] using hprimitive d hd chi.primitiveCharacter
            chi.primitiveCharacter_isPrimitive t
        _ ≤ 24 * (A : ℝ) * L := by
          have hlogNonneg :
              0 ≤ Real.log ((d : ℝ) * (|t| + 2)) := by
            apply Real.log_nonneg
            have hdOne : (1 : ℝ) ≤ d := by exact_mod_cast hd.le
            nlinarith [mul_le_mul_of_nonneg_left
              (show (1 : ℝ) ≤ |t| + 2 by linarith [abs_nonneg t])
              (by positivity : (0 : ℝ) ≤ d)]
          nlinarith [mul_le_mul hALreal hlog hlogNonneg
            (by positivity : (0 : ℝ) ≤ A)]
  have hunion := cast_ncard_union_le
    ((if (chi) = 1 then
        Complex.im ''
          (MeromorphicOn.divisor riemannZeta₁
            (closedBall ((2 : ℂ) + (t) * I) 3)).support
      else
        Complex.im ''
          (MeromorphicOn.divisor
            (DirichletCharacter.LFunction (chi).primitiveCharacter)
            (closedBall ((2 : ℂ) + (t) * I) 6)).support))
    (({pntOrdinate |
        inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
          |pntOrdinate - (t)| ≤ 1}))
  nlinarith

theorem dirichletTwoSidedBadHeights_finite
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (T : ℝ) :
    ((let pntMidpoint := (T) + 1 / 2
      ((if (chi) = 1 then
          Complex.im ''
            (MeromorphicOn.divisor riemannZeta₁
              (closedBall ((2 : ℂ) + pntMidpoint * I) 3)).support
        else
          Complex.im ''
            (MeromorphicOn.divisor
              (DirichletCharacter.LFunction (chi).primitiveCharacter)
              (closedBall ((2 : ℂ) + pntMidpoint * I) 6)).support) ∪
         ({pntOrdinate |
            inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
              |pntOrdinate - pntMidpoint| ≤ 1})) ∪
        (fun pntOrdinate : ℝ => -pntOrdinate) ''
          ((if (chi) = 1 then
              Complex.im ''
                (MeromorphicOn.divisor riemannZeta₁
                  (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 3)).support
            else
              Complex.im ''
                (MeromorphicOn.divisor
                  (DirichletCharacter.LFunction (chi).primitiveCharacter)
                  (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 6)).support) ∪
             ({pntOrdinate |
                inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                  |pntOrdinate - (-pntMidpoint)| ≤ 1})))).Finite := by
  have h :=
    (dirichletLocalBadOrdinates_finite chi (T + 1 / 2)).union
      ((dirichletLocalBadOrdinates_finite chi (-(T + 1 / 2))).image
        (fun gamma : ℝ => -gamma))
  rw [Complex.ofReal_neg] at h
  exact h

theorem exists_nat_ncard_dirichletTwoSidedBadHeights_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (T : ℝ),
          2 ≤ T →
            (((let pntMidpoint := (T) + 1 / 2
               ((if (chi) = 1 then
                   Complex.im ''
                     (MeromorphicOn.divisor riemannZeta₁
                       (closedBall ((2 : ℂ) + pntMidpoint * I) 3)).support
                 else
                   Complex.im ''
                     (MeromorphicOn.divisor
                       (DirichletCharacter.LFunction (chi).primitiveCharacter)
                       (closedBall ((2 : ℂ) + pntMidpoint * I) 6)).support) ∪
                  ({pntOrdinate |
                     inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                       |pntOrdinate - pntMidpoint| ≤ 1})) ∪
                 (fun pntOrdinate : ℝ => -pntOrdinate) ''
                   ((if (chi) = 1 then
                       Complex.im ''
                         (MeromorphicOn.divisor riemannZeta₁
                           (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 3)).support
                     else
                       Complex.im ''
                         (MeromorphicOn.divisor
                           (DirichletCharacter.LFunction (chi).primitiveCharacter)
                           (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 6)).support) ∪
                      ({pntOrdinate |
                         inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                           |pntOrdinate - (-pntMidpoint)| ≤ 1})))).ncard : ℝ) ≤
              72 * (A : ℝ) *
                Real.log ((q : ℝ) * (T + 2)) := by
  obtain ⟨AL, hAL, hprimitive⟩ :=
    exists_nat_ncard_support_divisor_LFunction_radiusSix_le
  obtain ⟨AZ, _, hzeta⟩ :=
    exists_nat_ncard_support_divisor_riemannZeta₁_radiusThree_le
  let A := max AL AZ
  refine ⟨A, hAL.trans (Nat.le_max_left AL AZ), ?_⟩
  intro q _ chi T hT
  let m := T + 1 / 2
  let P := ((if (chi) = 1 then
               Complex.im ''
                 (MeromorphicOn.divisor riemannZeta₁
                   (closedBall ((2 : ℂ) + (m) * I) 3)).support
             else
               Complex.im ''
                 (MeromorphicOn.divisor
                   (DirichletCharacter.LFunction (chi).primitiveCharacter)
                   (closedBall ((2 : ℂ) + (m) * I) 6)).support) ∪
              ({pntOrdinate |
                 inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                   |pntOrdinate - (m)| ≤ 1}))
  let N := ((if (chi) = 1 then
               Complex.im ''
                 (MeromorphicOn.divisor riemannZeta₁
                   (closedBall ((2 : ℂ) + ((-m)) * I) 3)).support
             else
               Complex.im ''
                 (MeromorphicOn.divisor
                   (DirichletCharacter.LFunction (chi).primitiveCharacter)
                   (closedBall ((2 : ℂ) + ((-m)) * I) 6)).support) ∪
              ({pntOrdinate |
                 inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                   |pntOrdinate - ((-m))| ≤ 1}))
  have hP : (P.ncard : ℝ) ≤
      36 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by
    apply cast_ncard_localBadOrdinates_le hAL hprimitive hzeta
      (Nat.le_max_left AL AZ) (Nat.le_max_right AL AZ) chi T m hT
    change |T + 1 / 2| = T + 1 / 2
    rw [abs_of_nonneg (by linarith)]
  have hN : (N.ncard : ℝ) ≤
      36 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by
    have hmneg : |(-m)| = T + 1 / 2 := by
      change |-(T + 1 / 2)| = T + 1 / 2
      rw [abs_neg, abs_of_nonneg (by linarith)]
    have h :=
      cast_ncard_localBadOrdinates_le hAL hprimitive hzeta
        (Nat.le_max_left AL AZ) (Nat.le_max_right AL AZ) chi T (-m) hT hmneg
    rw [Complex.ofReal_neg] at h
    exact h
  have hneg :
      ((((fun gamma : ℝ => -gamma) '' N).ncard : ℕ) : ℝ) =
        (N.ncard : ℝ) := by
    rw [Set.ncard_image_of_injective N]
    intro x y hxy
    linarith
  have hunion := cast_ncard_union_le P ((fun gamma : ℝ => -gamma) '' N)
  rw [hneg] at hunion
  change (((let pntMidpoint := (T) + 1 / 2
            ((if (chi) = 1 then
                Complex.im ''
                  (MeromorphicOn.divisor riemannZeta₁
                    (closedBall ((2 : ℂ) + pntMidpoint * I) 3)).support
              else
                Complex.im ''
                  (MeromorphicOn.divisor
                    (DirichletCharacter.LFunction (chi).primitiveCharacter)
                    (closedBall ((2 : ℂ) + pntMidpoint * I) 6)).support) ∪
               ({pntOrdinate |
                  inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                    |pntOrdinate - pntMidpoint| ≤ 1})) ∪
              (fun pntOrdinate : ℝ => -pntOrdinate) ''
                ((if (chi) = 1 then
                    Complex.im ''
                      (MeromorphicOn.divisor riemannZeta₁
                        (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 3)).support
                  else
                    Complex.im ''
                      (MeromorphicOn.divisor
                        (DirichletCharacter.LFunction (chi).primitiveCharacter)
                        (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 6)).support) ∪
                   ({pntOrdinate |
                      inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                        |pntOrdinate - (-pntMidpoint)| ≤ 1})))).ncard : ℝ) ≤ _
  simpa [m, P, N] using
    hunion.trans (by linarith)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Set

theorem exists_unitInterval_point_away_from_finite
    (S : Set ℝ) (hS : S.Finite) (T : ℝ) :
    ∃ T' : ℝ, T' ∈ Icc T (T + 1) ∧
      ∀ gamma ∈ S,
        1 / (2 * ((S.ncard : ℝ) + 1)) ≤ |T' - gamma| := by
  classical
  let n := S.ncard
  let delta : ℝ := 1 / ((n : ℝ) + 1)
  let radius : ℝ := delta / 2
  let grid : Fin (n + 1) → ℝ := fun i => T + (i : ℝ) * delta
  have hdelta : 0 < delta := by
    dsimp [delta]
    positivity
  have hradius :
      1 / (2 * ((S.ncard : ℝ) + 1)) = radius := by
    dsimp [radius, delta, n]
    field_simp
  have hgrid_mem (i : Fin (n + 1)) : grid i ∈ Icc T (T + 1) := by
    have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
    have hiReal : (i.val : ℝ) ≤ n := by exact_mod_cast hi
    constructor
    · dsimp [grid]
      have hmul : 0 ≤ (i.val : ℝ) * delta :=
        mul_nonneg (Nat.cast_nonneg _) hdelta.le
      linarith
    · have hmul : (i.val : ℝ) * delta ≤ 1 := by
        calc
          (i.val : ℝ) * delta ≤ (n : ℝ) * delta :=
            mul_le_mul_of_nonneg_right hiReal hdelta.le
          _ ≤ ((n : ℝ) + 1) * delta := by
            gcongr
            norm_num
          _ = 1 := by
            dsimp [delta]
            field_simp
      dsimp [grid]
      linarith
  by_contra! h
  have hnear : ∀ i : Fin (n + 1), ∃ gamma : S,
      |grid i - (gamma : ℝ)| < radius := by
    intro i
    obtain ⟨gamma, hgamma, hi⟩ := h (grid i) (hgrid_mem i)
    exact ⟨⟨gamma, hgamma⟩, by simpa [hradius] using hi⟩
  let f : Fin (n + 1) → S := fun i => Classical.choose (hnear i)
  have hf_near (i : Fin (n + 1)) :
      |grid i - (f i : ℝ)| < radius :=
    Classical.choose_spec (hnear i)
  let := hS.fintype
  have hcard : Fintype.card S < Fintype.card (Fin (n + 1)) := by
    simp only [Set.fintypeCard_eq_ncard, Fintype.card_fin]
    dsimp [n]
    omega
  obtain ⟨i, j, hij, hfij⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hsep_lt {i j : Fin (n + 1)} (hij : i < j) :
      delta ≤ |grid i - grid j| := by
    have hijNat : i.val + 1 ≤ j.val := Nat.succ_le_iff.mpr hij
    have hijReal : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast hijNat
    have horder : grid i ≤ grid j := by
      dsimp [grid]
      gcongr
      exact_mod_cast hij.le
    rw [abs_of_nonpos (sub_nonpos.mpr horder)]
    dsimp [grid]
    nlinarith [hdelta]
  have hsep : delta ≤ |grid i - grid j| := by
    rcases lt_or_gt_of_ne hij with hij' | hji'
    · exact hsep_lt hij'
    · simpa [abs_sub_comm] using hsep_lt hji'
  have hclose : |grid i - grid j| < radius + radius := calc
    |grid i - grid j| =
        |(grid i - (f i : ℝ)) + ((f j : ℝ) - grid j)| := by
          have hfij' : (f i : ℝ) = (f j : ℝ) :=
            congrArg Subtype.val hfij
          rw [hfij']
          congr 1
          ring
    _ ≤ |grid i - (f i : ℝ)| + |(f j : ℝ) - grid j| :=
      abs_add_le _ _
    _ < radius + radius :=
      add_lt_add (hf_near i) (by simpa [abs_sub_comm] using hf_near j)
  have htwo : radius + radius = delta := by
    dsimp [radius]
    ring
  rw [htwo] at hclose
  exact (not_lt_of_ge hsep) hclose

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Set
attribute [local instance] inducingEulerProductConductorNeZero
attribute [local instance] characterDecidableEq

theorem exists_nat_dirichletTwoSidedBadHeights_clearance :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (T : ℝ),
          2 ≤ T →
            ∃ T' : ℝ, T' ∈ Icc T (T + 1) ∧
              ∀ gamma ∈ (let pntMidpoint := (T) + 1 / 2
                         ((if (chi) = 1 then
                             Complex.im ''
                               (MeromorphicOn.divisor riemannZeta₁
                                 (Metric.closedBall ((2 : ℂ) + pntMidpoint * Complex.I) 3)).support
                           else
                             Complex.im ''
                               (MeromorphicOn.divisor
                                 (DirichletCharacter.LFunction (chi).primitiveCharacter)
                                 (Metric.closedBall
                                   ((2 : ℂ) + pntMidpoint * Complex.I) 6)).support) ∪
                            ({pntOrdinate |
                               inducingEulerProduct (chi) ((pntOrdinate : ℂ) * Complex.I) = 0 ∧
                                 |pntOrdinate - pntMidpoint| ≤ 1})) ∪
                           (fun pntOrdinate : ℝ => -pntOrdinate) ''
                             ((if (chi) = 1 then
                                 Complex.im ''
                                   (MeromorphicOn.divisor riemannZeta₁
                                     (Metric.closedBall
                                       ((2 : ℂ) + (-pntMidpoint) * Complex.I) 3)).support
                               else
                                 Complex.im ''
                                   (MeromorphicOn.divisor
                                     (DirichletCharacter.LFunction (chi).primitiveCharacter)
                                     (Metric.closedBall
                                       ((2 : ℂ) + (-pntMidpoint) * Complex.I) 6)).support) ∪
                                ({pntOrdinate |
                                   inducingEulerProduct (chi) ((pntOrdinate : ℂ) * Complex.I) = 0 ∧
                                     |pntOrdinate - (-pntMidpoint)| ≤ 1}))),
                1 / ((C : ℝ) *
                    Real.log ((q : ℝ) * (T + 2))) ≤
                  |T' - gamma| := by
  obtain ⟨A, hA, hcount⟩ :=
    exists_nat_ncard_dirichletTwoSidedBadHeights_le
  refine ⟨146 * A, by omega, ?_⟩
  intro q _ chi T hT
  let S := (let pntMidpoint := (T) + 1 / 2
            ((if (chi) = 1 then
                Complex.im ''
                  (MeromorphicOn.divisor riemannZeta₁
                    (Metric.closedBall ((2 : ℂ) + pntMidpoint * Complex.I) 3)).support
              else
                Complex.im ''
                  (MeromorphicOn.divisor
                    (DirichletCharacter.LFunction (chi).primitiveCharacter)
                    (Metric.closedBall ((2 : ℂ) + pntMidpoint * Complex.I) 6)).support) ∪
               ({pntOrdinate |
                  inducingEulerProduct (chi) ((pntOrdinate : ℂ) * Complex.I) = 0 ∧
                    |pntOrdinate - pntMidpoint| ≤ 1})) ∪
              (fun pntOrdinate : ℝ => -pntOrdinate) ''
                ((if (chi) = 1 then
                    Complex.im ''
                      (MeromorphicOn.divisor riemannZeta₁
                        (Metric.closedBall ((2 : ℂ) + (-pntMidpoint) * Complex.I) 3)).support
                  else
                    Complex.im ''
                      (MeromorphicOn.divisor
                        (DirichletCharacter.LFunction (chi).primitiveCharacter)
                        (Metric.closedBall ((2 : ℂ) + (-pntMidpoint) * Complex.I) 6)).support) ∪
                   ({pntOrdinate |
                      inducingEulerProduct (chi) ((pntOrdinate : ℂ) * Complex.I) = 0 ∧
                        |pntOrdinate - (-pntMidpoint)| ≤ 1})))
  let L := Real.log ((q : ℝ) * (T + 2))
  obtain ⟨T', hT'mem, hclear⟩ :=
    exists_unitInterval_point_away_from_finite S
      (dirichletTwoSidedBadHeights_finite chi T) T
  refine ⟨T', hT'mem, ?_⟩
  intro gamma hgamma
  change gamma ∈ S at hgamma
  change 1 / (((146 * A : ℕ) : ℝ) * L) ≤ |T' - gamma|
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hscale : (4 : ℝ) ≤ (q : ℝ) * (T + 2) := by
    nlinarith [mul_le_mul hq (show (4 : ℝ) ≤ T + 2 by linarith)
      (by norm_num : (0 : ℝ) ≤ 4) (by positivity : (0 : ℝ) ≤ q)]
  have hlogFour : (1 : ℝ) < Real.log 4 := by
    rw [Real.log_four_eq]
    nlinarith [Real.log_two_gt_d9]
  have hLone : (1 : ℝ) ≤ L := by
    have hlogScale : Real.log 4 ≤ L := by
      dsimp [L]
      exact Real.log_le_log (by norm_num) hscale
    exact hlogFour.le.trans hlogScale
  have hcount' : (S.ncard : ℝ) ≤ 72 * (A : ℝ) * L := by
    simpa [S, L] using hcount q chi T hT
  have hAreal : (1 : ℝ) ≤ A := by exact_mod_cast (by omega : 1 ≤ A)
  have hAL : (1 : ℝ) ≤ (A : ℝ) * L := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hAreal) (zero_le_one.trans hLone)]
  have hden' :
      2 * ((S.ncard : ℝ) + 1) ≤ 146 * (A : ℝ) * L := by
    nlinarith
  have hden :
      2 * ((S.ncard : ℝ) + 1) ≤ (((146 * A : ℕ) : ℝ) * L) := by
    simpa using hden'
  exact (one_div_le_one_div_of_le (by positivity) hden).trans
    (hclear gamma hgamma)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Function Set

noncomputable def selectedDivisor
    (f : ℂ -> ℂ) (c : ℂ) (R : ℝ) : Function.locallyFinsuppWithin
      (closedBall c (2 * R)) ℤ :=
  MeromorphicOn.divisor f (closedBall c (2 * R))

noncomputable def selectedZeroProduct
    (f : ℂ -> ℂ) (c : ℂ) (R : ℝ) : ℂ -> ℂ :=
  ∏ᶠ rho : ℂ, (fun z => z - rho) ^ selectedDivisor f c R rho

noncomputable def selectedRawFactor
    (f : ℂ -> ℂ) (c : ℂ) (R : ℝ) : ℂ -> ℂ :=
  (selectedZeroProduct f c R)⁻¹ * f

noncomputable def selectedRegularFactor
    (f : ℂ -> ℂ) (c : ℂ) (R : ℝ) : ℂ -> ℂ :=
  toMeromorphicNFOn (selectedRawFactor f c R)
    (closedBall c (4 * R))

theorem selectedDivisor_support_finite
    (f : ℂ -> ℂ) (c : ℂ) (R : ℝ) :
    (selectedDivisor f c R).support.Finite :=
  (selectedDivisor f c R).finiteSupport (isCompact_closedBall c (2 * R))

theorem analyticOrderAt_ne_top_on_closedBall
    {f : ℂ -> ℂ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0)
    {z : ℂ} (hz : z ∈ closedBall c R) :
    analyticOrderAt f z ≠ ⊤ := by
  have hc_mem : c ∈ closedBall c R := mem_closedBall_self hR
  apply hf.analyticOrderAt_ne_top_of_isPreconnected
    (convex_closedBall c R).isPreconnected hc_mem hz
  rw [(hf c hc_mem).analyticOrderAt_eq_zero.mpr hc]
  exact WithTop.zero_ne_top

theorem selectedDivisor_apply_eq_order
    {f : ℂ -> ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
    {z : ℂ} (hz : z ∈ closedBall c (2 * R)) :
    selectedDivisor f c R z = (analyticOrderNatAt f z : ℤ) := by
  have hf_inner : AnalyticOnNhd ℂ f (closedBall c (2 * R)) :=
    hf.mono (closedBall_subset_closedBall (by linarith))
  have hfinite := analyticOrderAt_ne_top_on_closedBall (by positivity)
    hf_inner hc hz
  rw [selectedDivisor, MeromorphicOn.AnalyticOnNhd.divisor_apply hf_inner hz,
    ← Nat.cast_analyticOrderNatAt hfinite, ENat.map_coe, WithTop.untop₀_coe]

theorem selectedDivisor_nonneg
    {f : ℂ -> ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) :
    0 ≤ selectedDivisor f c R :=
  MeromorphicOn.AnalyticOnNhd.divisor_nonneg
    (hf.mono (closedBall_subset_closedBall (by linarith)))

theorem meromorphic_selectedZeroProduct
    (f : ℂ -> ℂ) (c : ℂ) (R : ℝ) :
    Meromorphic (selectedZeroProduct f c R) := by
  simpa [selectedZeroProduct] using
    (Function.FactorizedRational.meromorphicNFOn_univ
      (selectedDivisor f c R)).meromorphicOn

theorem meromorphicOn_selectedRawFactor
    {f : ℂ -> ℂ} {c : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) :
    MeromorphicOn (selectedRawFactor f c R) (closedBall c (4 * R)) :=
  (meromorphic_selectedZeroProduct f c R).meromorphicOn.inv.mul
    hf.meromorphicOn

theorem meromorphicOrderAt_selectedRawFactor
    {f : ℂ -> ℂ} {c z : ℂ} {R : ℝ}
    (hfz : AnalyticAt ℂ f z) :
    meromorphicOrderAt (selectedRawFactor f c R) z =
      -(selectedDivisor f c R z : WithTop ℤ) +
        (analyticOrderAt f z).map (↑) := by
  rw [selectedRawFactor,
    meromorphicOrderAt_mul
      ((meromorphic_selectedZeroProduct f c R z).inv) hfz.meromorphicAt,
    meromorphicOrderAt_inv,
    selectedZeroProduct,
    Function.FactorizedRational.meromorphicOrderAt_eq
      (selectedDivisor f c R) (selectedDivisor_support_finite f c R),
    hfz.meromorphicOrderAt_eq]

theorem meromorphicOrderAt_selectedRawFactor_eq_zero
    {f : ℂ -> ℂ} {c z : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
    (hz : z ∈ closedBall c (2 * R)) :
    meromorphicOrderAt (selectedRawFactor f c R) z = 0 := by
  have hz_outer : z ∈ closedBall c (4 * R) :=
    closedBall_subset_closedBall (by linarith) hz
  have hfinite := analyticOrderAt_ne_top_on_closedBall (by positivity) hf hc hz_outer
  rw [meromorphicOrderAt_selectedRawFactor (hf z hz_outer),
    selectedDivisor_apply_eq_order hR hf hc hz,
    ← Nat.cast_analyticOrderNatAt hfinite, ENat.map_coe]
  simp

theorem meromorphicOrderAt_selectedRawFactor_nonneg
    {f : ℂ -> ℂ} {c z : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
    (hz : z ∈ closedBall c (4 * R)) :
    0 ≤ meromorphicOrderAt (selectedRawFactor f c R) z := by
  by_cases hz_inner : z ∈ closedBall c (2 * R)
  · rw [meromorphicOrderAt_selectedRawFactor_eq_zero hR hf hc hz_inner]
  · have hfinite := analyticOrderAt_ne_top_on_closedBall (by positivity) hf hc hz
    rw [meromorphicOrderAt_selectedRawFactor (hf z hz),
      selectedDivisor, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz_inner,
      ← Nat.cast_analyticOrderNatAt hfinite, ENat.map_coe]
    simp only [WithTop.coe_zero, neg_zero, zero_add]
    exact_mod_cast Nat.zero_le (analyticOrderNatAt f z)

theorem analyticOnNhd_selectedRegularFactor
    {f : ℂ -> ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0) :
    AnalyticOnNhd ℂ (selectedRegularFactor f c R) (closedBall c (4 * R)) := by
  intro z hz
  have hraw := meromorphicOn_selectedRawFactor hf
  have hnf := meromorphicNFOn_toMeromorphicNFOn
    (selectedRawFactor f c R) (closedBall c (4 * R)) hz
  unfold selectedRegularFactor
  rw [← hnf.meromorphicOrderAt_nonneg_iff_analyticAt,
    meromorphicOrderAt_toMeromorphicNFOn hraw hz]
  exact meromorphicOrderAt_selectedRawFactor_nonneg hR hf hc hz

theorem selectedRegularFactor_ne_zero
    {f : ℂ -> ℂ} {c z : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
    (hz : z ∈ closedBall c (2 * R)) :
    selectedRegularFactor f c R z ≠ 0 := by
  have hz_outer : z ∈ closedBall c (4 * R) :=
    closedBall_subset_closedBall (by linarith) hz
  have hraw := meromorphicOn_selectedRawFactor hf
  have hnf := meromorphicNFOn_toMeromorphicNFOn
    (selectedRawFactor f c R) (closedBall c (4 * R)) hz_outer
  unfold selectedRegularFactor
  rw [← hnf.meromorphicOrderAt_eq_zero_iff,
    meromorphicOrderAt_toMeromorphicNFOn hraw hz_outer]
  exact meromorphicOrderAt_selectedRawFactor_eq_zero hR hf hc hz

theorem selectedZeroProduct_ne_zero_of_divisor_eq_zero
    {f : ℂ -> ℂ} {c z : ℂ} {R : ℝ}
    (hz : selectedDivisor f c R z = 0) :
    selectedZeroProduct f c R z ≠ 0 := by
  simpa [selectedZeroProduct] using
    (Function.FactorizedRational.ne_zero (d := selectedDivisor f c R) hz)

theorem selectedRegularFactor_eq_raw
    {f : ℂ -> ℂ} {c z : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R)))
    (hz : z ∈ closedBall c (4 * R))
    (hPz : selectedZeroProduct f c R z ≠ 0) :
    selectedRegularFactor f c R z = selectedRawFactor f c R z := by
  have hraw := meromorphicOn_selectedRawFactor hf
  have hP_analytic : AnalyticAt ℂ (selectedZeroProduct f c R) z := by
    unfold selectedZeroProduct
    exact Function.FactorizedRational.analyticAt
      (selectedDivisor_nonneg hR hf z)
  have hraw_nf : MeromorphicNFAt (selectedRawFactor f c R) z := by
    apply AnalyticAt.meromorphicNFAt
    unfold selectedRawFactor
    exact (hP_analytic.inv hPz).mul (hf z hz)
  rw [selectedRegularFactor,
    toMeromorphicNFOn_eq_toMeromorphicNFAt hraw hz,
    toMeromorphicNFAt_eq_self.2 hraw_nf]

theorem selectedDivisor_apply_center_eq_zero
    {f : ℂ -> ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0) :
    selectedDivisor f c R c = 0 := by
  rw [selectedDivisor_apply_eq_order hR hf hc (by simp [hR.le])]
  have horder := (hf c (by simp [hR.le])).analyticOrderAt_eq_zero.mpr hc
  simp [analyticOrderNatAt, horder]

theorem selectedDivisor_apply_eq_zero_of_ne_zero
    {f : ℂ -> ℂ} {c z : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
    (hz : z ∈ closedBall c (2 * R)) (hfz : f z ≠ 0) :
    selectedDivisor f c R z = 0 := by
  rw [selectedDivisor_apply_eq_order hR hf hc hz]
  have hz_outer : z ∈ closedBall c (4 * R) :=
    closedBall_subset_closedBall (by linarith) hz
  have horder := (hf z hz_outer).analyticOrderAt_eq_zero.mpr hfz
  simp [analyticOrderNatAt, horder]

theorem norm_selectedZeroProduct_center_le_sphere
    {f : ℂ -> ℂ} {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
    (hw : w ∈ sphere c (4 * R)) :
    ‖selectedZeroProduct f c R c‖ ≤ ‖selectedZeroProduct f c R w‖ := by
  let D := selectedDivisor f c R
  have hD : D.support.Finite := selectedDivisor_support_finite f c R
  have hmul (x : ℂ) : (fun rho => (x - rho) ^ D rho).mulSupport ⊆ hD.toFinset := by
    intro rho hrho
    apply hD.mem_toFinset.mpr
    intro hzero
    simp [hzero] at hrho
  rw [selectedZeroProduct, Function.FactorizedRational.finprod_eq_fun hD]
  change ‖∏ᶠ rho : ℂ, (c - rho) ^ D rho‖ ≤
    ‖∏ᶠ rho : ℂ, (w - rho) ^ D rho‖
  rw [finprod_eq_prod_of_mulSupport_subset _ (hmul c),
    finprod_eq_prod_of_mulSupport_subset _ (hmul w), norm_prod, norm_prod]
  apply Finset.prod_le_prod
  · intro rho hrho
    exact norm_nonneg _
  · intro rho hrho
    have hrho_support : rho ∈ D.support := hD.mem_toFinset.mp hrho
    have hrho_inner : rho ∈ closedBall c (2 * R) := D.supportWithinDomain hrho_support
    have hrho_dist : dist rho c ≤ 2 * R := mem_closedBall.mp hrho_inner
    have hbase : ‖c - rho‖ ≤ ‖w - rho‖ := by
      have htriangle := dist_triangle w rho c
      rw [mem_sphere] at hw
      rw [hw] at htriangle
      calc
        ‖c - rho‖ = dist rho c := by
          rw [dist_eq_norm]
          simpa only [neg_sub] using (norm_neg (c - rho)).symm
        _ ≤ 2 * R := hrho_dist
        _ ≤ dist w rho := by linarith [htriangle, hrho_dist]
        _ = ‖w - rho‖ := dist_eq_norm w rho
    rw [selectedDivisor_apply_eq_order hR hf hc hrho_inner]
    simp only [zpow_natCast, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hbase _

theorem norm_selectedRegularFactor_le_on_outer_sphere
    {f : ℂ -> ℂ} {c w : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
    (hbound : ∀ z ∈ sphere c (4 * R),
      ‖f z‖ ≤ Real.exp M * ‖f c‖)
    (hw : w ∈ sphere c (4 * R)) :
    ‖selectedRegularFactor f c R w‖ ≤
      Real.exp M * ‖selectedRegularFactor f c R c‖ := by
  have hc_outer : c ∈ closedBall c (4 * R) := by simp [hR.le]
  have hw_outer : w ∈ closedBall c (4 * R) := sphere_subset_closedBall hw
  have hw_not_inner : w ∉ closedBall c (2 * R) := by
    intro hw_inner
    have hw_dist := mem_sphere.mp hw
    have hw_inner_dist := mem_closedBall.mp hw_inner
    linarith
  have hDc := selectedDivisor_apply_center_eq_zero hR hf hc
  have hDw : selectedDivisor f c R w = 0 := by
    unfold selectedDivisor
    exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hw_not_inner
  have hPc := selectedZeroProduct_ne_zero_of_divisor_eq_zero hDc
  have hPw := selectedZeroProduct_ne_zero_of_divisor_eq_zero hDw
  rw [selectedRegularFactor_eq_raw hR hf hw_outer hPw,
    selectedRegularFactor_eq_raw hR hf hc_outer hPc]
  simp only [selectedRawFactor, Pi.mul_apply, Pi.inv_apply, norm_mul, norm_inv]
  have hPnorm := norm_selectedZeroProduct_center_le_sphere hR hf hc hw
  have hPinv : ‖selectedZeroProduct f c R w‖⁻¹ ≤
      ‖selectedZeroProduct f c R c‖⁻¹ :=
    (inv_le_inv₀ (norm_pos_iff.mpr hPw) (norm_pos_iff.mpr hPc)).2 hPnorm
  calc
    ‖selectedZeroProduct f c R w‖⁻¹ * ‖f w‖
        ≤ ‖selectedZeroProduct f c R w‖⁻¹ *
            (Real.exp M * ‖f c‖) :=
      mul_le_mul_of_nonneg_left (hbound w hw) (inv_nonneg.mpr (norm_nonneg _))
    _ ≤ ‖selectedZeroProduct f c R c‖⁻¹ *
          (Real.exp M * ‖f c‖) :=
      mul_le_mul_of_nonneg_right hPinv (mul_nonneg (Real.exp_pos M).le (norm_nonneg _))
    _ = Real.exp M *
          (‖selectedZeroProduct f c R c‖⁻¹ * ‖f c‖) := by ring

theorem norm_selectedRegularFactor_le_on_outer_closedBall
    {f : ℂ -> ℂ} {c z : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
    (hbound : ∀ w ∈ sphere c (4 * R),
      ‖f w‖ ≤ Real.exp M * ‖f c‖)
    (hz : z ∈ closedBall c (4 * R)) :
    ‖selectedRegularFactor f c R z‖ ≤
      Real.exp M * ‖selectedRegularFactor f c R c‖ := by
  have h4R : 4 * R ≠ 0 := by positivity
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ((analyticOnNhd_selectedRegularFactor hR hf hc).differentiableOn.diffContOnCl_ball
      (by rfl))
  · intro w hw
    apply norm_selectedRegularFactor_le_on_outer_sphere hR hf hc hbound
    simpa [frontier_ball c h4R] using hw
  · simpa [closure_ball c h4R] using hz

theorem norm_logDeriv_selectedRegularFactor_le
    {f : ℂ -> ℂ} {c s : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
    (hbound : ∀ z ∈ sphere c (4 * R), ‖f z‖ ≤ Real.exp M * ‖f c‖)
    (hs : s ∈ closedBall c R) :
    ‖logDeriv (selectedRegularFactor f c R) s‖ ≤ 16 * M / R := by
  let G := selectedRegularFactor f c R
  have hG : AnalyticOnNhd ℂ G (closedBall c (4 * R)) :=
    analyticOnNhd_selectedRegularFactor hR hf hc
  have hGne {z : ℂ} (hz : z ∈ closedBall c (2 * R)) : G z ≠ 0 :=
    selectedRegularFactor_ne_zero hR hf hc hz
  have hlogDiff : DifferentiableOn ℂ (logDeriv G) (ball c (2 * R)) := by
    intro z hz
    have hz' : z ∈ closedBall c (2 * R) := mem_closedBall.mpr (mem_ball.mp hz).le
    have hz'' : z ∈ closedBall c (4 * R) :=
      closedBall_subset_closedBall (by linarith) hz'
    exact (by
      simpa [logDeriv] using ((hG z hz'').deriv.div (hG z hz'') (hGne hz'))
      : AnalyticAt ℂ (logDeriv G) z).differentiableAt.differentiableWithinAt
  obtain ⟨H, hHc, hH⟩ := hlogDiff.isExactOn_ball.with_val_at c 0
  have hHDiff : DifferentiableOn ℂ H (ball c (2 * R)) :=
    fun z hz => (hH z hz).differentiableAt.differentiableWithinAt
  have hc_ball : c ∈ ball c (2 * R) := mem_ball_self (by positivity)
  have hGDiff : DifferentiableOn ℂ G (ball c (2 * R)) := by
    intro z hz
    exact (hG z (closedBall_subset_closedBall (by linarith)
      (mem_closedBall.mpr (mem_ball.mp hz).le))).differentiableAt.differentiableWithinAt
  have hEDiff : DifferentiableOn ℂ (Complex.exp ∘ H) (ball c (2 * R)) := by
    intro z hz
    exact (Complex.differentiableAt_exp.comp z
      (hH z hz).differentiableAt).differentiableWithinAt
  have hlogEq : EqOn (logDeriv (Complex.exp ∘ H)) (logDeriv G) (ball c (2 * R)) := by
    intro z hz
    rw [logDeriv_comp Complex.differentiableAt_exp (hH z hz).differentiableAt]
    simp only [logDeriv_apply, (Complex.hasDerivAt_exp _).deriv,
      div_self (Complex.exp_ne_zero _), one_mul, (hH z hz).deriv]
  obtain ⟨a, ha, hEq⟩ := (logDeriv_eqOn_iff hEDiff hGDiff isOpen_ball
    (convex_ball c (2 * R)).isPreconnected (fun z hz => hGne
      (mem_closedBall.mpr (mem_ball.mp hz).le))
    (fun z _ => Complex.exp_ne_zero (H z))).mp hlogEq
  have hGc : G c ≠ 0 := hGne (by simp [hR.le])
  have ha_eq : a = (G c)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa [hHc, smul_eq_mul] using (hEq hc_ball).symm
  have hHre {z : ℂ} (hz : z ∈ ball c (2 * R)) : (H z).re ≤ M := by
    have hz_outer : z ∈ closedBall c (4 * R) :=
      closedBall_subset_closedBall (by linarith)
        (mem_closedBall.mpr (mem_ball.mp hz).le)
    have hmax := norm_selectedRegularFactor_le_on_outer_closedBall hR hf hc hbound hz_outer
    have hexp : ‖Complex.exp (H z)‖ ≤ Real.exp M := by
      change ‖(Complex.exp ∘ H) z‖ ≤ Real.exp M
      rw [hEq hz, ha_eq]
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
      calc
        ‖G c‖⁻¹ * ‖G z‖ ≤ ‖G c‖⁻¹ * (Real.exp M * ‖G c‖) :=
          mul_le_mul_of_nonneg_left hmax (inv_nonneg.mpr (norm_nonneg _))
        _ = Real.exp M := by field_simp
    rw [Complex.norm_exp] at hexp
    exact Real.exp_le_exp.mp hexp
  have hHbound {w : ℂ} (hw : w ∈ sphere s (R / 2)) : ‖H w‖ ≤ 6 * M := by
    have hws : dist w s = R / 2 := mem_sphere.mp hw
    have hsc : dist s c ≤ R := by simpa [dist_comm] using mem_closedBall.mp hs
    have hwc : ‖w - c‖ ≤ 3 * R / 2 := by
      rw [← dist_eq_norm]
      linarith [dist_triangle w s c]
    have huc : w - c ∈ ball (0 : ℂ) (2 * R) := by
      rw [mem_ball_zero_iff]
      linarith
    have hBC := Complex.borelCaratheodory_zero hM (f := fun u => H (c + u)) (R := 2 * R)
      (by
        intro u hu
        have hcu : c + u ∈ ball c (2 * R) := by
          simpa [mem_ball, dist_eq_norm] using hu
        exact ((hH (c + u) hcu).differentiableAt.comp u
          (by fun_prop)).differentiableWithinAt)
      (by
        intro u hu
        have hcu : c + u ∈ ball c (2 * R) := by
          simpa [mem_ball, dist_eq_norm] using hu
        exact hHre hcu)
      (by positivity) huc (by simpa using hHc)
    have hden : 0 < 2 * R - ‖w - c‖ := by linarith
    calc
      ‖H w‖ = ‖H (c + (w - c))‖ := by ring_nf
      _ ≤ 2 * M * ‖w - c‖ / (2 * R - ‖w - c‖) := hBC
      _ ≤ 6 * M := by
        rw [div_le_iff₀ hden]
        nlinarith [mul_nonneg hM.le (norm_nonneg (w - c))]
  have hclosure : closedBall s (R / 2) ⊆ ball c (2 * R) := by
    intro w hw
    have hws : dist w s ≤ R / 2 := mem_closedBall.mp hw
    have hsc : dist s c ≤ R := by simpa [dist_comm] using mem_closedBall.mp hs
    exact mem_ball.mpr (by linarith [dist_triangle w s c])
  have hCauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by positivity : 0 < R / 2)
    (hHDiff.diffContOnCl_ball hclosure)
    (fun w hw => hHbound hw)
  rw [(hH s (hclosure (mem_closedBall_self (by positivity)))).deriv] at hCauchy
  calc
    ‖logDeriv G s‖ ≤ 6 * M / (R / 2) := hCauchy
    _ ≤ 16 * M / R := by
      field_simp
      nlinarith

theorem logDeriv_factorizedRational_eq_finsum
    {D : ℂ -> ℤ} (hD : D.support.Finite) {s : ℂ} (hs : D s = 0) :
    logDeriv (∏ᶠ rho : ℂ, (fun z => z - rho) ^ D rho) s =
      ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho) := by
  have hmul : (fun rho : ℂ => (fun z : ℂ => z - rho) ^ D rho).mulSupport ⊆
      hD.toFinset := by
    rw [Function.FactorizedRational.mulSupport]
    exact hD.coe_toFinset.ge
  rw [finprod_eq_prod_of_mulSupport_subset _ hmul]
  have hprod : (∏ rho ∈ hD.toFinset, (fun z : ℂ => z - rho) ^ D rho) =
      fun z => ∏ rho ∈ hD.toFinset, (z - rho) ^ D rho := by ext z; simp
  rw [hprod, logDeriv_prod]
  · rw [finsum_eq_sum_of_support_subset]
    · apply Finset.sum_congr rfl
      intro rho _
      rw [logDeriv_fun_zpow (by fun_prop)]
      simp [logDeriv_apply, div_eq_mul_inv]
    · intro rho hrho
      apply hD.mem_toFinset.mpr
      intro hzero
      simp [hzero] at hrho
  · intro rho hrho
    have hrho := Function.mem_support.mp (hD.mem_toFinset.mp hrho)
    exact zpow_ne_zero _ (sub_ne_zero.mpr (fun h => hrho (h ▸ hs)))
  · intro rho hrho
    have hrho := Function.mem_support.mp (hD.mem_toFinset.mp hrho)
    exact (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z - rho) s).zpow
      (.inl (sub_ne_zero.mpr (fun h => hrho (h ▸ hs))))

theorem logDeriv_selectedRegularFactor_eq_sub_finsum
    {f : ℂ -> ℂ} {c s : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R))) (hc : f c ≠ 0)
    (hs : s ∈ closedBall c R) (hfs : f s ≠ 0) :
    logDeriv (selectedRegularFactor f c R) s = logDeriv f s -
      ∑ᶠ rho : ℂ, ((selectedDivisor f c R rho : ℤ) : ℂ) / (s - rho) := by
  have hs_inner : s ∈ closedBall c (2 * R) :=
    closedBall_subset_closedBall (by linarith) hs
  have hs_outer : s ∈ closedBall c (4 * R) :=
    closedBall_subset_closedBall (by linarith) hs
  have hDs := selectedDivisor_apply_eq_zero_of_ne_zero hR hf hc hs_inner hfs
  have hPs := selectedZeroProduct_ne_zero_of_divisor_eq_zero hDs
  have hPa : AnalyticAt ℂ (selectedZeroProduct f c R) s := by
    unfold selectedZeroProduct
    exact Function.FactorizedRational.analyticAt (selectedDivisor_nonneg hR hf s)
  have hrawa : AnalyticAt ℂ (selectedRawFactor f c R) s := by
    unfold selectedRawFactor
    exact (hPa.inv hPs).mul (hf s hs_outer)
  have hraw := meromorphicOn_selectedRawFactor hf
  have heq : selectedRegularFactor f c R =ᶠ[nhds s] selectedRawFactor f c R := by
    simpa [selectedRegularFactor, toMeromorphicNFAt_eq_self.2 hrawa.meromorphicNFAt] using
      toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hraw hs_outer
  have hlogeq : logDeriv (selectedRegularFactor f c R) s =
      logDeriv (selectedRawFactor f c R) s := by
    simp only [logDeriv_apply]
    rw [heq.deriv_eq, heq.self_of_nhds]
  rw [hlogeq]
  have hrawfun : selectedRawFactor f c R =
      fun z => f z / selectedZeroProduct f c R z := by
    funext z
    simp [selectedRawFactor, div_eq_mul_inv, mul_comm]
  rw [hrawfun, logDeriv_div s hfs hPs (hf s hs_outer).differentiableAt
    hPa.differentiableAt]
  rw [selectedZeroProduct, logDeriv_factorizedRational_eq_finsum
    (selectedDivisor_support_finite f c R) hDs]

theorem norm_logDeriv_sub_divisor_finsum_le
    {f : ℂ → ℂ} {c s : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M)
    (hf : AnalyticOnNhd ℂ f (closedBall c (4 * R)))
    (hc : f c ≠ 0)
    (hbound : ∀ z ∈ sphere c (4 * R),
      ‖f z‖ ≤ Real.exp M * ‖f c‖)
    (hs : s ∈ closedBall c R) (hfs : f s ≠ 0) :
    ‖logDeriv f s - ∑ᶠ rho : ℂ,
      ((MeromorphicOn.divisor f (closedBall c (2 * R))) rho : ℂ) /
        (s - rho)‖ ≤ 16 * M / R := by
  have hid := logDeriv_selectedRegularFactor_eq_sub_finsum hR hf hc hs hfs
  rw [selectedDivisor] at hid
  rw [← hid]
  rcases hM.eq_or_lt with rfl | hM
  · simp only [mul_zero, zero_div]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hεR : 0 < ε * R / 16 := by positivity
    have hb : ∀ z ∈ sphere c (4 * R),
        ‖f z‖ ≤ Real.exp (ε * R / 16) * ‖f c‖ := by
      intro z hz
      exact (hbound z hz).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr hεR.le) (norm_nonneg _))
    have he := norm_logDeriv_selectedRegularFactor_le hR hεR hf hc hb hs
    exact he.trans_eq (by field_simp [hR.ne']; ring)
  · exact norm_logDeriv_selectedRegularFactor_le hR hM hf hc hbound hs

end PrimeGap186
