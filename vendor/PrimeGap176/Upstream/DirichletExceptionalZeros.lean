/-
Adapted from OpenAI, PrimeGaps186 (Apache-2.0), commit 61340d0.
See LICENSE-Apache-2.0.txt and NOTICE-PrimeGaps186.md.
Ported selected declarations to Mathlib v4.32.1.
-/
import PrimeGap176.Upstream.DirichletExplicitFormula

noncomputable section

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
attribute [local instance] inducingEulerProductConductorNeZero

theorem exists_nat_nonprincipalNontrivialLFunctionZero_eq_of_sq_eq_one :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (rho1 rho2 : ℂ),
          chi ^ 2 = 1 →
            (chi ≠ 1 ∧
              DirichletCharacter.completedLFunction chi.primitiveCharacter rho1 = 0) →
              (chi ≠ 1 ∧
                DirichletCharacter.completedLFunction chi.primitiveCharacter rho2 = 0) →
                1 - 1 / ((M : ℝ) ^ 2 *
                  Real.log ((q : ℝ) * (|rho1.im| + 2))) ≤ rho1.re →
                  1 - 1 / ((M : ℝ) ^ 2 *
                    Real.log ((q : ℝ) * (|rho2.im| + 2))) ≤ rho2.re →
                    rho1 = rho2 := by
  obtain ⟨Mreal, hMreal, hreal⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_real_simple_of_sq_eq_one
  obtain ⟨Mpair, hMpair, hpair⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_eq_of_sq_eq_one_of_im_eq_zero
  let M := max Mreal Mpair
  have hMtwo : 2 ≤ M := hMreal.trans (le_max_left _ _)
  refine ⟨M, hMtwo, ?_⟩
  intro q _ chi rho1 rho2 hsquare hrho1 hrho2 hnear1 hnear2
  let L1 : ℝ := Real.log ((q : ℝ) * (|rho1.im| + 2))
  let L2 : ℝ := Real.log ((q : ℝ) * (|rho2.im| + 2))
  have hL1pos : 0 < L1 := by
    dsimp [L1]
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two (two_le_level_height (q := q) rho1.im))
  have hL2pos : 0 < L2 := by
    dsimp [L2]
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two (two_le_level_height (q := q) rho2.im))
  have hnearReal1 : 1 - 1 / ((Mreal : ℝ) ^ 2 * L1) ≤ rho1.re := by
    apply near_one_of_le (one_le_two.trans hMreal) (le_max_left _ _) hL1pos
    simpa only [M, L1] using hnear1
  have hnearReal2 : 1 - 1 / ((Mreal : ℝ) ^ 2 * L2) ≤ rho2.re := by
    apply near_one_of_le (one_le_two.trans hMreal) (le_max_left _ _) hL2pos
    simpa only [M, L2] using hnear2
  have him1 := (hreal q chi rho1 hsquare hrho1
    (by simpa only [L1] using hnearReal1)).1
  have him2 := (hreal q chi rho2 hsquare hrho2
    (by simpa only [L2] using hnearReal2)).1
  have hnearPair1 : 1 - 1 / ((Mpair : ℝ) ^ 2 * L1) ≤ rho1.re := by
    apply near_one_of_le (one_le_two.trans hMpair) (le_max_right _ _) hL1pos
    simpa only [M, L1] using hnear1
  have hnearPair2 : 1 - 1 / ((Mpair : ℝ) ^ 2 * L2) ≤ rho2.re := by
    apply near_one_of_le (one_le_two.trans hMpair) (le_max_right _ _) hL2pos
    simpa only [M, L2] using hnear2
  exact hpair q chi rho1 rho2 hsquare hrho1 hrho2 him1 him2
    (by simpa only [L1] using hnearPair1)
    (by simpa only [L2] using hnearPair2)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open ArithmeticFunction Complex

theorem four_factor_character_phase_nonneg
    {N n : ℕ} (chi1 chi2 : DirichletCharacter ℂ N)
    (hsquare1 : chi1 ^ 2 = 1) (hsquare2 : chi2 ^ 2 = 1) :
    0 ≤ ((1 : DirichletCharacter ℂ N) n).re + (chi1 n).re +
      (chi2 n).re + ((chi1 * chi2) n).re := by
  by_cases hunit : IsUnit (n : ZMod N)
  · have hsq1 : chi1 n ^ 2 = 1 := by
      rw [← chi1.pow_apply' two_ne_zero, hsquare1,
        MulChar.one_apply hunit]
    have hsq2 : chi2 n ^ 2 = 1 := by
      rw [← chi2.pow_apply' two_ne_zero, hsquare2,
        MulChar.one_apply hunit]
    rcases sq_eq_one_iff.mp hsq1 with h1 | h1 <;>
      rcases sq_eq_one_iff.mp hsq2 with h2 | h2 <;>
      rw [MulChar.one_apply hunit, MulChar.mul_apply, h1, h2] <;>
      norm_num
  · simp [MulChar.map_nonunit, hunit]

theorem four_factor_neg_logDeriv_LSeries_nonneg
    {N : ℕ} (chi1 chi2 : DirichletCharacter ℂ N)
    (hsquare1 : chi1 ^ 2 = 1) (hsquare2 : chi2 ^ 2 = 1)
    {sigma : ℝ} (hsigma : 1 < sigma) :
    0 ≤ (-logDeriv (LSeries (fun n : ℕ =>
        (1 : DirichletCharacter ℂ N) n)) (sigma : ℂ)).re +
      (-logDeriv (LSeries (fun n : ℕ => chi1 n)) (sigma : ℂ)).re +
      (-logDeriv (LSeries (fun n : ℕ => chi2 n)) (sigma : ℂ)).re +
      (-logDeriv (LSeries (fun n : ℕ => (chi1 * chi2) n))
        (sigma : ℂ)).re := by
  have hseries (chi : DirichletCharacter ℂ N) :
      (-logDeriv (LSeries (fun n : ℕ => chi n)) (sigma : ℂ)).re =
        ∑' n : ℕ, vonMangoldt n * (n : ℝ) ^ (-sigma) *
          (chi n).re := by
    simpa using re_neg_logDeriv_LSeries_eq_phase_tsum chi hsigma 0
  rw [hseries (1 : DirichletCharacter ℂ N), hseries chi1,
    hseries chi2, hseries (chi1 * chi2)]
  have hsum (chi : DirichletCharacter ℂ N) :
      Summable fun n : ℕ =>
        vonMangoldt n * (n : ℝ) ^ (-sigma) * (chi n).re := by
    simpa using
      summable_vonMangoldt_rpow_mul_character_phase chi hsigma 0
  rw [← (hsum (1 : DirichletCharacter ℂ N)).tsum_add (hsum chi1),
    ← ((hsum (1 : DirichletCharacter ℂ N)).add (hsum chi1)).tsum_add
      (hsum chi2),
    ← (((hsum (1 : DirichletCharacter ℂ N)).add (hsum chi1)).add
      (hsum chi2)).tsum_add (hsum (chi1 * chi2))]
  refine tsum_nonneg fun n => ?_
  have hweight : 0 ≤ vonMangoldt n * (n : ℝ) ^ (-sigma) :=
    mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hphase :=
    four_factor_character_phase_nonneg chi1 chi2 hsquare1 hsquare2 (n := n)
  calc
    0 ≤ (vonMangoldt n * (n : ℝ) ^ (-sigma)) *
        (((1 : DirichletCharacter ℂ N) n).re + (chi1 n).re +
          (chi2 n).re + ((chi1 * chi2) n).re) :=
      mul_nonneg hweight hphase
    _ = vonMangoldt n * (n : ℝ) ^ (-sigma) *
          ((1 : DirichletCharacter ℂ N) n).re +
        vonMangoldt n * (n : ℝ) ^ (-sigma) * (chi1 n).re +
        vonMangoldt n * (n : ℝ) ^ (-sigma) * (chi2 n).re +
        vonMangoldt n * (n : ℝ) ^ (-sigma) *
          ((chi1 * chi2) n).re := by ring

theorem four_factor_zeta_neg_logDeriv_LSeries_nonneg
    {N : ℕ} (chi1 chi2 : DirichletCharacter ℂ N)
    (hsquare1 : chi1 ^ 2 = 1) (hsquare2 : chi2 ^ 2 = 1)
    {sigma : ℝ} (hsigma : 1 < sigma) :
    0 ≤ (-logDeriv riemannZeta (sigma : ℂ)).re +
      (-logDeriv (LSeries (fun n : ℕ => chi1 n)) (sigma : ℂ)).re +
      (-logDeriv (LSeries (fun n : ℕ => chi2 n)) (sigma : ℂ)).re +
      (-logDeriv (LSeries (fun n : ℕ => (chi1 * chi2) n))
        (sigma : ℂ)).re := by
  have hpos := four_factor_neg_logDeriv_LSeries_nonneg
    chi1 chi2 hsquare1 hsquare2 hsigma
  have hle := neg_logDeriv_principal_LSeries_re_le_riemannZeta
    (N := N) hsigma
  linarith

theorem four_factor_zeta_neg_logDeriv_LFunction_nonneg
    {N : ℕ} [NeZero N]
    (chi1 chi2 : DirichletCharacter ℂ N)
    (hsquare1 : chi1 ^ 2 = 1) (hsquare2 : chi2 ^ 2 = 1)
    {sigma : ℝ} (hsigma : 1 < sigma) :
    0 ≤ (-logDeriv riemannZeta (sigma : ℂ)).re +
      (-logDeriv (DirichletCharacter.LFunction chi1) (sigma : ℂ)).re +
      (-logDeriv (DirichletCharacter.LFunction chi2) (sigma : ℂ)).re +
      (-logDeriv (DirichletCharacter.LFunction (chi1 * chi2))
        (sigma : ℂ)).re := by
  rw [neg_logDeriv_LFunction_eq_LSeries chi1 (by simpa using hsigma),
    neg_logDeriv_LFunction_eq_LSeries chi2 (by simpa using hsigma),
    neg_logDeriv_LFunction_eq_LSeries (chi1 * chi2)
      (by simpa using hsigma)]
  exact four_factor_zeta_neg_logDeriv_LSeries_nonneg
    chi1 chi2 hsquare1 hsquare2 hsigma

theorem four_factor_logDeriv_le_neg_logDeriv_riemannZeta
    {q : ℕ} [NeZero q]
    (chi1 chi2 : DirichletCharacter ℂ q)
    (hsquare1 : chi1 ^ 2 = 1) (hsquare2 : chi2 ^ 2 = 1)
    {sigma : ℝ} (hsigma : 1 < sigma) :
    (logDeriv (DirichletCharacter.LFunction chi1) (sigma : ℂ)).re +
        (logDeriv (DirichletCharacter.LFunction chi2) (sigma : ℂ)).re +
          (logDeriv (DirichletCharacter.LFunction (chi1 * chi2))
            (sigma : ℂ)).re ≤
      (-logDeriv riemannZeta (sigma : ℂ)).re := by
  have hpos := four_factor_zeta_neg_logDeriv_LFunction_nonneg
    chi1 chi2 hsquare1 hsquare2 hsigma
  simp only [Complex.neg_re] at hpos ⊢
  linarith

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex

theorem mul_ne_one_of_sq_eq_one_of_ne
    {q : ℕ} {chi1 chi2 : DirichletCharacter ℂ q}
    (hsquare1 : chi1 ^ 2 = 1) (hne : chi1 ≠ chi2) :
    chi1 * chi2 ≠ 1 := by
  intro hproduct
  have hself : chi1⁻¹ = chi1 :=
    inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hsquare1)
  have hother : chi1⁻¹ = chi2 := inv_eq_of_mul_eq_one_right hproduct
  exact hne (hself.symm.trans hother)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex
attribute [local instance] inducingEulerProductConductorNeZero

theorem exists_nat_nonprincipalNontrivialLFunctionZero_character_eq_of_sq_eq_one_of_im_eq_zero :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi1 chi2 : DirichletCharacter ℂ q) (rho1 rho2 : ℂ),
          chi1 ^ 2 = 1 →
            chi2 ^ 2 = 1 →
              (chi1 ≠ 1 ∧
                DirichletCharacter.completedLFunction chi1.primitiveCharacter rho1 = 0) →
                (chi2 ≠ 1 ∧
                  DirichletCharacter.completedLFunction chi2.primitiveCharacter rho2 = 0) →
                  rho1.im = 0 →
                    rho2.im = 0 →
                      1 - 1 / ((M : ℝ) ^ 2 *
                        Real.log ((q : ℝ) * (|rho1.im| + 2))) ≤ rho1.re →
                        1 - 1 / ((M : ℝ) ^ 2 *
                          Real.log ((q : ℝ) * (|rho2.im| + 2))) ≤ rho2.re →
                          chi1 = chi2 := by
  obtain ⟨A, _, hselected⟩ :=
    exists_nat_selectedNonprincipalNontrivialZeros_sum_sub_le_re_logDeriv_LFunction
  obtain ⟨C, hC, hzeta⟩ :=
    exists_pos_neg_logDeriv_riemannZeta_re_lt_inv_sub_one_add
  let K : ℝ := (16 * (A : ℝ) + 3) / 3
  have hlogTwo : 0 < Real.log 2 := Real.log_pos one_lt_two
  let R : ℝ := 2 + 3 * K + C / Real.log 2
  let D : ℝ := max 2 (max (1 / Real.log 2) R)
  obtain ⟨M, hM⟩ := exists_nat_gt D
  let m : ℝ := M
  have hmTwo : (2 : ℝ) < m := by
    dsimp [m]
    exact (le_max_left 2 (max (1 / Real.log 2) R)).trans_lt
      (by simpa [D] using hM)
  have hMtwo : 2 ≤ M := by
    have hcast : (2 : ℝ) ≤ (M : ℝ) := by simpa [m] using hmTwo.le
    exact_mod_cast hcast
  have hmInvLog : 1 / Real.log 2 < m := by
    dsimp [m]
    exact ((le_max_left (1 / Real.log 2) R).trans
      (le_max_right 2 _)).trans_lt (by simpa [D] using hM)
  have hmThreshold : R < m := by
    dsimp [m]
    exact ((le_max_right (1 / Real.log 2) R).trans
      (le_max_right 2 _)).trans_lt (by simpa [D] using hM)
  have hmLogTwo : 1 < m * Real.log 2 := by
    calc
      1 = (1 / Real.log 2) * Real.log 2 := by field_simp
      _ < m * Real.log 2 := mul_lt_mul_of_pos_right hmInvLog hlogTwo
  have hmargin : C / Real.log 2 < m - 2 - 3 * K := by
    dsimp [R] at hmThreshold
    linarith
  refine ⟨M, hMtwo, ?_⟩
  intro q _ chi1 chi2 rho1 rho2 hsquare1 hsquare2 hrho1 hrho2
    him1 him2 hbeta1 hbeta2
  by_contra hne
  have hproduct : chi1 * chi2 ≠ 1 :=
    mul_ne_one_of_sq_eq_one_of_ne hsquare1 hne
  let L : ℝ := Real.log ((q : ℝ) * 2)
  let a : ℝ := 1 / (m * L)
  let sigma : ℝ := 1 + a
  have hscale : (2 : ℝ) ≤ (q : ℝ) * 2 := by
    simpa using two_le_level_height (q := q) 0
  have hlogLower : Real.log 2 ≤ L := by
    dsimp [L]
    exact Real.log_le_log zero_lt_two hscale
  have hLpos : 0 < L := hlogTwo.trans_le hlogLower
  have hmpos : 0 < m := by linarith
  have hmLpos : 0 < m * L := mul_pos hmpos hLpos
  have hmLone : 1 < m * L :=
    hmLogTwo.trans_le (mul_le_mul_of_nonneg_left hlogLower hmpos.le)
  have haPos : 0 < a := by dsimp [a]; positivity
  have haLtOne : a < 1 := by
    dsimp [a]
    rw [one_div]
    exact (inv_lt_one₀ hmLpos).2 hmLone
  have hsigmaOne : 1 < sigma := by dsimp [sigma]; linarith
  have hsigmaTwo : sigma < 2 := by dsimp [sigma]; linarith
  obtain ⟨hchi1, _, _, hrho1One⟩ :=
    (isNonprincipalNontrivialLFunctionZero_iff chi1 rho1).1 hrho1
  obtain ⟨hchi2, _, _, hrho2One⟩ :=
    (isNonprincipalNontrivialLFunctionZero_iff chi2 rho2).1 hrho2
  have hbeta1' : 1 - 1 / (m ^ 2 * L) ≤ rho1.re := by
    simpa [m, L, him1] using hbeta1
  have hbeta2' : 1 - 1 / (m ^ 2 * L) ≤ rho2.re := by
    simpa [m, L, him2] using hbeta2
  have hreciprocal1 :
      (m - 1) * L ≤ (sigma - rho1.re)⁻¹ := by
    simpa [sigma, a] using mul_sub_one_le_inv_one_add_inv_sub
      (m := m) (L := L) (beta := rho1.re) hmTwo.le hLpos
        hbeta1' hrho1One
  have hreciprocal2 :
      (m - 1) * L ≤ (sigma - rho2.re)⁻¹ := by
    simpa [sigma, a] using mul_sub_one_le_inv_one_add_inv_sub
      (m := m) (L := L) (beta := rho2.re) hmTwo.le hLpos
        hbeta2' hrho2One
  have hresidual : (16 * (A : ℝ) + 3) * L / 3 = K * L := by
    dsimp [K]
    ring
  have hcharLower (chi : DirichletCharacter ℂ q) (rho : ℂ)
      (hchi : chi ≠ 1)
      (hrho : (chi ≠ 1 ∧
                DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0))
      (him : rho.im = 0)
      (hreciprocal : (m - 1) * L ≤ (sigma - rho.re)⁻¹) :
      (m - 1 - K) * L ≤
        (logDeriv (DirichletCharacter.LFunction chi) (sigma : ℂ)).re := by
    let Zone : ℂ →₀ ℕ := Finsupp.single rho 1
    have hZoneSupport :
        ∀ z ∈ Zone.support,
          (chi ≠ 1 ∧
            DirichletCharacter.completedLFunction chi.primitiveCharacter z = 0) ∧
            |z.im - 0| ≤ 1 := by
      intro z hz
      rw [Finsupp.support_single rho one_ne_zero] at hz
      simp only [Finset.mem_singleton] at hz
      subst z
      exact ⟨hrho, by simp [him]⟩
    have horder := one_le_LFunction_order_of_nonprincipal_zero hrho
    have hZoneMult :
        ∀ z : ℂ,
          Zone z ≤ analyticOrderNatAt
            (DirichletCharacter.LFunction chi) z := by
      intro z
      by_cases hz : z = rho
      · subst z
        simpa [Zone] using horder
      · simp [Zone, hz]
    have hraw := hselected q chi hchi 0 sigma Zone
      hsigmaOne.le hsigmaTwo.le hZoneSupport hZoneMult
    simp only [abs_zero, zero_add] at hraw
    change Zone.sum (fun z n =>
        (n : ℝ) * (((((sigma : ℂ) + (0 : ℝ) * I - z)⁻¹).re))) -
        (16 * (A : ℝ) + 3) * L / 3 ≤
      (logDeriv (DirichletCharacter.LFunction chi)
        ((sigma : ℂ) + (0 : ℝ) * I)).re at hraw
    have hZoneSum :
        Zone.sum (fun z n =>
          (n : ℝ) *
            (((((sigma : ℂ) + (0 : ℝ) * I - z)⁻¹).re))) =
            (sigma - rho.re)⁻¹ := by
      calc
        _ = ((1 : ℕ) : ℝ) *
            ((((sigma : ℂ) + (0 : ℝ) * I - rho)⁻¹).re) := by
          dsimp [Zone]
          exact Finsupp.sum_single_index (a := rho) (b := 1)
            (h := fun (z : ℂ) (n : ℕ) =>
              (n : ℝ) *
                (((((sigma : ℂ) + (0 : ℝ) * I - z)⁻¹).re)))
            (by norm_num)
        _ = (sigma - rho.re)⁻¹ := by
          rw [Nat.cast_one, one_mul]
          simpa [him] using re_inv_same_height sigma rho
    rw [hZoneSum, hresidual] at hraw
    have hraw' :
        (sigma - rho.re)⁻¹ - K * L ≤
          (logDeriv (DirichletCharacter.LFunction chi) (sigma : ℂ)).re := by
      simpa using hraw
    nlinarith only [hreciprocal, hraw']
  have hchi1Lower :=
    hcharLower chi1 rho1 hchi1 hrho1 him1 hreciprocal1
  have hchi2Lower :=
    hcharLower chi2 rho2 hchi2 hrho2 him2 hreciprocal2
  let Zempty : ℂ →₀ ℕ := 0
  have hEmptySupport :
      ∀ z ∈ Zempty.support,
        ((chi1 * chi2) ≠ 1 ∧
          DirichletCharacter.completedLFunction (chi1 * chi2).primitiveCharacter z = 0) ∧
          |z.im - 0| ≤ 1 := by
    intro z hz
    simp [Zempty] at hz
  have hEmptyMult :
      ∀ z : ℂ,
        Zempty z ≤ analyticOrderNatAt
          (DirichletCharacter.LFunction (chi1 * chi2)) z := by
    intro z
    simp [Zempty]
  have hproductRaw := hselected q (chi1 * chi2) hproduct 0 sigma Zempty
    hsigmaOne.le hsigmaTwo.le hEmptySupport hEmptyMult
  simp only [abs_zero, zero_add] at hproductRaw
  change Zempty.sum (fun z n =>
      (n : ℝ) *
        (((((sigma : ℂ) + (0 : ℝ) * I - z)⁻¹).re))) -
      (16 * (A : ℝ) + 3) * L / 3 ≤
    (logDeriv (DirichletCharacter.LFunction (chi1 * chi2))
      ((sigma : ℂ) + (0 : ℝ) * I)).re at hproductRaw
  have hproductLower :
      -K * L ≤
        (logDeriv (DirichletCharacter.LFunction (chi1 * chi2))
          (sigma : ℂ)).re := by
    rw [show Zempty.sum (fun z n =>
        (n : ℝ) *
          (((((sigma : ℂ) + (0 : ℝ) * I - z)⁻¹).re))) = 0 by
          simp [Zempty],
      hresidual] at hproductRaw
    simpa using hproductRaw
  have hfour := four_factor_logDeriv_le_neg_logDeriv_riemannZeta
    chi1 chi2 hsquare1 hsquare2 hsigmaOne
  have hpoleSigma : (sigma - 1)⁻¹ = m * L := by
    have heq : sigma - 1 = (m * L)⁻¹ := by
      dsimp [sigma, a]
      rw [one_div]
      ring
    rw [heq, inv_inv]
  have hzetaBound := hzeta sigma hsigmaOne hsigmaTwo
  rw [hpoleSigma] at hzetaBound
  have hzetaUpper :
      (-logDeriv riemannZeta (sigma : ℂ)).re < m * L + C :=
    hzetaBound
  have hlower :
      (2 * m - 2 - 3 * K) * L ≤
        (logDeriv (DirichletCharacter.LFunction chi1) (sigma : ℂ)).re +
          (logDeriv (DirichletCharacter.LFunction chi2) (sigma : ℂ)).re +
            (logDeriv (DirichletCharacter.LFunction (chi1 * chi2))
              (sigma : ℂ)).re := by
    nlinarith only [hchi1Lower, hchi2Lower, hproductLower]
  have hsumUpper :
      (logDeriv (DirichletCharacter.LFunction chi1) (sigma : ℂ)).re +
          (logDeriv (DirichletCharacter.LFunction chi2) (sigma : ℂ)).re +
            (logDeriv (DirichletCharacter.LFunction (chi1 * chi2))
              (sigma : ℂ)).re < m * L + C :=
    hfour.trans_lt hzetaUpper
  have hmarginPos : 0 < m - 2 - 3 * K :=
    (div_pos hC hlogTwo).trans hmargin
  have hmarginLog : C < (m - 2 - 3 * K) * L := by
    calc
      C = (C / Real.log 2) * Real.log 2 := by field_simp
      _ < (m - 2 - 3 * K) * Real.log 2 :=
        mul_lt_mul_of_pos_right hmargin hlogTwo
      _ ≤ (m - 2 - 3 * K) * L :=
        mul_le_mul_of_nonneg_left hlogLower hmarginPos.le
  have hstrict :
      m * L + C < (2 * m - 2 - 3 * K) * L := by
    nlinarith only [hmarginLog, hmpos, hLpos]
  exact (not_lt_of_ge hlower) (hsumUpper.trans hstrict)

theorem exists_nat_nonprincipalNontrivialLFunctionZero_character_eq_of_sq_eq_one :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi1 chi2 : DirichletCharacter ℂ q) (rho1 rho2 : ℂ),
          chi1 ^ 2 = 1 →
            chi2 ^ 2 = 1 →
              (chi1 ≠ 1 ∧
                DirichletCharacter.completedLFunction chi1.primitiveCharacter rho1 = 0) →
                (chi2 ≠ 1 ∧
                  DirichletCharacter.completedLFunction chi2.primitiveCharacter rho2 = 0) →
                  1 - 1 / ((M : ℝ) ^ 2 *
                    Real.log ((q : ℝ) * (|rho1.im| + 2))) ≤ rho1.re →
                    1 - 1 / ((M : ℝ) ^ 2 *
                      Real.log ((q : ℝ) * (|rho2.im| + 2))) ≤ rho2.re →
                      chi1 = chi2 := by
  obtain ⟨Mreal, hMreal, hreal⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_real_simple_of_sq_eq_one
  obtain ⟨Mchar, hMchar, hchar⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_character_eq_of_sq_eq_one_of_im_eq_zero
  let M := max Mreal Mchar
  have hMtwo : 2 ≤ M := hMreal.trans (le_max_left _ _)
  refine ⟨M, hMtwo, ?_⟩
  intro q _ chi1 chi2 rho1 rho2 hsquare1 hsquare2 hrho1 hrho2
    hnear1 hnear2
  let L1 : ℝ := Real.log ((q : ℝ) * (|rho1.im| + 2))
  let L2 : ℝ := Real.log ((q : ℝ) * (|rho2.im| + 2))
  have hscale1 : (2 : ℝ) ≤ (q : ℝ) * (|rho1.im| + 2) :=
    two_le_level_height (q := q) rho1.im
  have hscale2 : (2 : ℝ) ≤ (q : ℝ) * (|rho2.im| + 2) :=
    two_le_level_height (q := q) rho2.im
  have hL1pos : 0 < L1 := by
    dsimp [L1]
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two hscale1)
  have hL2pos : 0 < L2 := by
    dsimp [L2]
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two hscale2)
  have hnearReal1 :
      1 - 1 / ((Mreal : ℝ) ^ 2 * L1) ≤ rho1.re := by
    apply near_one_of_le (one_le_two.trans hMreal)
      (le_max_left _ _) hL1pos
    simpa only [M, L1] using hnear1
  have hnearReal2 :
      1 - 1 / ((Mreal : ℝ) ^ 2 * L2) ≤ rho2.re := by
    apply near_one_of_le (one_le_two.trans hMreal)
      (le_max_left _ _) hL2pos
    simpa only [M, L2] using hnear2
  have him1 := (hreal q chi1 rho1 hsquare1 hrho1
    (by simpa only [L1] using hnearReal1)).1
  have him2 := (hreal q chi2 rho2 hsquare2 hrho2
    (by simpa only [L2] using hnearReal2)).1
  have hnearChar1 :
      1 - 1 / ((Mchar : ℝ) ^ 2 * L1) ≤ rho1.re := by
    apply near_one_of_le (one_le_two.trans hMchar)
      (le_max_right _ _) hL1pos
    simpa only [M, L1] using hnear1
  have hnearChar2 :
      1 - 1 / ((Mchar : ℝ) ^ 2 * L2) ≤ rho2.re := by
    apply near_one_of_le (one_le_two.trans hMchar)
      (le_max_right _ _) hL2pos
    simpa only [M, L2] using hnear2
  exact hchar q chi1 chi2 rho1 rho2 hsquare1 hsquare2 hrho1 hrho2
    him1 him2 (by simpa only [L1] using hnearChar1)
      (by simpa only [L2] using hnearChar2)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
attribute [local instance] inducingEulerProductConductorNeZero

theorem exists_nat_nonprincipalNontrivialLFunctionZero_sq_eq_one_real_simple :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (rho : ℂ),
          (chi ≠ 1 ∧
            DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) →
            1 - 1 / ((M : ℝ) ^ 2 *
              Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re →
              chi ^ 2 = 1 ∧
                rho.im = 0 ∧
                  analyticOrderNatAt
                    (DirichletCharacter.LFunction chi) rho = 1 := by
  obtain ⟨Mnonquad, hMnonquad, hnonquad⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_re_lt_of_sq_ne_one
  obtain ⟨Mreal, hMreal, hreal⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_real_simple_of_sq_eq_one
  let M := max Mnonquad Mreal
  have hMtwo : 2 ≤ M := hMnonquad.trans (le_max_left _ _)
  refine ⟨M, hMtwo, ?_⟩
  intro q _ chi rho hrho hnear
  let L : ℝ := Real.log ((q : ℝ) * (|rho.im| + 2))
  have hLpos : 0 < L := by
    dsimp [L]
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two (two_le_level_height (q := q) rho.im))
  have hnearNonquad :
      1 - 1 / ((Mnonquad : ℝ) ^ 2 * L) ≤ rho.re := by
    apply near_one_of_le (one_le_two.trans hMnonquad)
      (le_max_left _ _) hLpos
    simpa only [M, L] using hnear
  have hsquare : chi ^ 2 = 1 := by
    by_contra hsquare
    have hleft := hnonquad q chi rho hsquare hrho
    exact (not_lt_of_ge (by simpa only [L] using hnearNonquad)) hleft
  have hnearReal :
      1 - 1 / ((Mreal : ℝ) ^ 2 * L) ≤ rho.re := by
    apply near_one_of_le (one_le_two.trans hMreal)
      (le_max_right _ _) hLpos
    simpa only [M, L] using hnear
  have hrealSimple := hreal q chi rho hsquare hrho
    (by simpa only [L] using hnearReal)
  exact ⟨hsquare, hrealSimple.1, hrealSimple.2⟩

theorem exists_nat_nonprincipalNontrivialLFunctionZero_character_eq_and_zero_eq :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi1 chi2 : DirichletCharacter ℂ q) (rho1 rho2 : ℂ),
          (chi1 ≠ 1 ∧
            DirichletCharacter.completedLFunction chi1.primitiveCharacter rho1 = 0) →
            (chi2 ≠ 1 ∧
              DirichletCharacter.completedLFunction chi2.primitiveCharacter rho2 = 0) →
              1 - 1 / ((M : ℝ) ^ 2 *
                Real.log ((q : ℝ) * (|rho1.im| + 2))) ≤ rho1.re →
                1 - 1 / ((M : ℝ) ^ 2 *
                  Real.log ((q : ℝ) * (|rho2.im| + 2))) ≤ rho2.re →
                  chi1 = chi2 ∧ rho1 = rho2 := by
  obtain ⟨Mshape, hMshape, hshape⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_sq_eq_one_real_simple
  obtain ⟨Mchar, hMchar, hchar⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_character_eq_of_sq_eq_one
  obtain ⟨Mzero, hMzero, hzero⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_eq_of_sq_eq_one
  let M := max Mshape (max Mchar Mzero)
  have hMtwo : 2 ≤ M := hMshape.trans (le_max_left _ _)
  refine ⟨M, hMtwo, ?_⟩
  intro q _ chi1 chi2 rho1 rho2 hrho1 hrho2 hnear1 hnear2
  let L1 : ℝ := Real.log ((q : ℝ) * (|rho1.im| + 2))
  let L2 : ℝ := Real.log ((q : ℝ) * (|rho2.im| + 2))
  have hL1pos : 0 < L1 := by
    dsimp [L1]
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two (two_le_level_height (q := q) rho1.im))
  have hL2pos : 0 < L2 := by
    dsimp [L2]
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two (two_le_level_height (q := q) rho2.im))
  have hnearShape1 :
      1 - 1 / ((Mshape : ℝ) ^ 2 * L1) ≤ rho1.re := by
    apply near_one_of_le (one_le_two.trans hMshape)
      (le_max_left _ _) hL1pos
    simpa only [M, L1] using hnear1
  have hnearShape2 :
      1 - 1 / ((Mshape : ℝ) ^ 2 * L2) ≤ rho2.re := by
    apply near_one_of_le (one_le_two.trans hMshape)
      (le_max_left _ _) hL2pos
    simpa only [M, L2] using hnear2
  have hshape1 := hshape q chi1 rho1 hrho1
    (by simpa only [L1] using hnearShape1)
  have hshape2 := hshape q chi2 rho2 hrho2
    (by simpa only [L2] using hnearShape2)
  have hMcharM : Mchar ≤ M :=
    (le_max_left Mchar Mzero).trans (le_max_right Mshape _)
  have hMzeroM : Mzero ≤ M :=
    (le_max_right Mchar Mzero).trans (le_max_right Mshape _)
  have hnearChar1 :
      1 - 1 / ((Mchar : ℝ) ^ 2 * L1) ≤ rho1.re := by
    apply near_one_of_le (one_le_two.trans hMchar) hMcharM hL1pos
    simpa only [M, L1] using hnear1
  have hnearChar2 :
      1 - 1 / ((Mchar : ℝ) ^ 2 * L2) ≤ rho2.re := by
    apply near_one_of_le (one_le_two.trans hMchar) hMcharM hL2pos
    simpa only [M, L2] using hnear2
  have hcharEq := hchar q chi1 chi2 rho1 rho2 hshape1.1 hshape2.1
    hrho1 hrho2 (by simpa only [L1] using hnearChar1)
      (by simpa only [L2] using hnearChar2)
  have hnearZero1 :
      1 - 1 / ((Mzero : ℝ) ^ 2 * L1) ≤ rho1.re := by
    apply near_one_of_le (one_le_two.trans hMzero) hMzeroM hL1pos
    simpa only [M, L1] using hnear1
  have hnearZero2 :
      1 - 1 / ((Mzero : ℝ) ^ 2 * L2) ≤ rho2.re := by
    apply near_one_of_le (one_le_two.trans hMzero) hMzeroM hL2pos
    simpa only [M, L2] using hnear2
  refine ⟨hcharEq, ?_⟩
  subst chi2
  exact hzero q chi1 rho1 rho2 hshape1.1 hrho1 hrho2
    (by simpa only [L1] using hnearZero1)
    (by simpa only [L2] using hnearZero2)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric

noncomputable def dirichletLFunctionProduct
    (q : ℕ) [NeZero q] (s : ℂ) : ℂ :=
  ∏ chi : DirichletCharacter ℂ q,
    DirichletCharacter.LFunction chi s

noncomputable def regularizedDirichletLFunctionProduct
    (q : ℕ) [NeZero q] (s : ℂ) : ℂ :=
  open Classical in
  DirichletCharacter.LFunctionTrivChar₁ q s *
    ∏ chi ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      DirichletCharacter.LFunction chi s

theorem regularizedDirichletLFunctionProduct_eq_sub_one_mul_of_ne_one
    (q : ℕ) [NeZero q] {s : ℂ} (hs : s ≠ 1) :
    regularizedDirichletLFunctionProduct q s =
      (s - 1) * dirichletLFunctionProduct q s := by
  classical
  rw [regularizedDirichletLFunctionProduct,
    DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
    dirichletLFunctionProduct]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun chi : DirichletCharacter ℂ q =>
      DirichletCharacter.LFunction chi s)
    (Finset.mem_univ (1 : DirichletCharacter ℂ q))]
  ring

theorem regularizedDirichletLFunctionProduct_apply_one_ne_zero
    (q : ℕ) [NeZero q] :
    regularizedDirichletLFunctionProduct q 1 ≠ 0 := by
  classical
  rw [regularizedDirichletLFunctionProduct, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff]
  refine ⟨DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q, ?_⟩
  intro chi hchi
  exact DirichletCharacter.LFunction_apply_one_ne_zero
    (Finset.ne_of_mem_erase hchi)

theorem regularizedDirichletLFunctionProduct_eq_zero_iff
    (q : ℕ) [NeZero q] (rho : ℂ) :
    regularizedDirichletLFunctionProduct q rho = 0 ↔
      rho ≠ 1 ∧
        ∃ chi : DirichletCharacter ℂ q,
          DirichletCharacter.LFunction chi rho = 0 := by
  classical
  constructor
  · intro hzero
    have hrho : rho ≠ 1 := by
      intro h
      subst rho
      exact regularizedDirichletLFunctionProduct_apply_one_ne_zero q hzero
    have hproduct : dirichletLFunctionProduct q rho = 0 := by
      rw [regularizedDirichletLFunctionProduct_eq_sub_one_mul_of_ne_one q hrho,
        mul_eq_zero] at hzero
      exact hzero.resolve_left (sub_ne_zero.mpr hrho)
    unfold dirichletLFunctionProduct at hproduct
    rw [Finset.prod_eq_zero_iff] at hproduct
    obtain ⟨chi, _, hchi⟩ := hproduct
    exact ⟨hrho, chi, hchi⟩
  · rintro ⟨hrho, chi, hchi⟩
    rw [regularizedDirichletLFunctionProduct_eq_sub_one_mul_of_ne_one q hrho]
    have hproduct : dirichletLFunctionProduct q rho = 0 := by
      unfold dirichletLFunctionProduct
      exact Finset.prod_eq_zero (Finset.mem_univ chi) hchi
    rw [hproduct, mul_zero]

theorem near_one_of_le_of_scale_le
    {m M : ℕ} {l L beta : ℝ}
    (hm : 1 ≤ m) (hmM : m ≤ M) (hl : 0 < l) (hlL : l ≤ L)
    (hnear : 1 - 1 / ((M : ℝ) ^ 2 * L) ≤ beta) :
    1 - 1 / ((m : ℝ) ^ 2 * l) ≤ beta := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_trans ?_ hnear
  gcongr

theorem re_pos_of_near_one
    {M q : ℕ} [NeZero q] {rho : ℂ} (hM : 2 ≤ M)
    (hnear : 1 - 1 / ((M : ℝ) ^ 2 *
      Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re) :
    0 < rho.re := by
  let L : ℝ := Real.log ((q : ℝ) * (|rho.im| + 2))
  have hlog : (1 / 2 : ℝ) < L := by
    have hhalf : (1 / 2 : ℝ) < Real.log 2 :=
      (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans
        Real.log_two_gt_d9
    exact hhalf.trans_le
      (Real.log_le_log zero_lt_two
        (by simpa [L] using two_le_level_height (q := q) rho.im))
  have hMcast : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := zero_lt_two.trans_le hMcast
  have hMsquare : (4 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hden : (1 : ℝ) < (M : ℝ) ^ 2 * L := by
    calc
      (1 : ℝ) < 4 * (1 / 2 : ℝ) := by norm_num
      _ ≤ (M : ℝ) ^ 2 * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hMsquare (by norm_num)
      _ < (M : ℝ) ^ 2 * L :=
        mul_lt_mul_of_pos_left hlog (sq_pos_of_pos hMpos)
  have hinv : 1 / ((M : ℝ) ^ 2 * L) < 1 :=
    (div_lt_one (zero_lt_one.trans hden)).2 hden
  dsimp [L] at hinv
  linarith

theorem re_lt_one_of_constituent_zero
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) {rho : ℂ}
    (hrho : rho ≠ 1) (hzero : DirichletCharacter.LFunction chi rho = 0) :
    rho.re < 1 := by
  apply lt_of_not_ge
  intro hre
  exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re chi
    (.inr hrho) hre) hzero

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
attribute [local instance] inducingEulerProductConductorNeZero

theorem exists_nat_regularizedDirichletLFunctionProduct_zero_structure :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q] (rho : ℂ),
        1 - 1 / ((M : ℝ) ^ 2 *
          Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re →
          regularizedDirichletLFunctionProduct q rho = 0 →
            analyticOrderNatAt
                (regularizedDirichletLFunctionProduct q) rho = 1 ∧
              ∃ chi : DirichletCharacter ℂ q,
                (chi ≠ 1 ∧
                  DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) ∧
                  chi ^ 2 = 1 ∧
                    rho.im = 0 ∧
                      analyticOrderNatAt
                          (DirichletCharacter.LFunction chi) rho = 1 ∧
                        ∀ psi : DirichletCharacter ℂ q,
                          (psi ≠ 1 ∧
                            DirichletCharacter.completedLFunction psi.primitiveCharacter rho = 0) →
                            psi = chi := by
  classical
  obtain ⟨Mprincipal, hMprincipal, hprincipal⟩ :=
    exists_nat_principal_LFunction_openStrip_zero_re_lt
  obtain ⟨Mshape, hMshape, hshape⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_sq_eq_one_real_simple
  obtain ⟨Munique, hMunique, hunique⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_character_eq_and_zero_eq
  let M := max Mprincipal (max Mshape Munique)
  have hMtwo : 2 ≤ M := hMprincipal.trans (le_max_left _ _)
  refine ⟨M, hMtwo, ?_⟩
  intro q _ rho hnear hproductZero
  obtain ⟨hrhoOne, chi, hchiZero⟩ :=
    (regularizedDirichletLFunctionProduct_eq_zero_iff q rho).mp hproductZero
  have hrhoPos : 0 < rho.re := re_pos_of_near_one hMtwo hnear
  have hrhoLt : rho.re < 1 :=
    re_lt_one_of_constituent_zero chi hrhoOne hchiZero
  let Lq : ℝ := Real.log ((q : ℝ) * (|rho.im| + 2))
  let L0 : ℝ := Real.log (|rho.im| + 2)
  have hLqPos : 0 < Lq := by
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two
        (by simpa [Lq] using two_le_level_height (q := q) rho.im))
  have hL0Pos : 0 < L0 := by
    apply Real.log_pos
    linarith [abs_nonneg rho.im]
  have hL0Lq : L0 ≤ Lq := by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have ht : (0 : ℝ) < |rho.im| + 2 := by
      linarith [abs_nonneg rho.im]
    apply Real.log_le_log ht
    nlinarith
  have hnearPrincipal :
      1 - 1 / ((Mprincipal : ℝ) ^ 2 * L0) ≤ rho.re := by
    apply near_one_of_le_of_scale_le (one_le_two.trans hMprincipal)
      (le_max_left _ _) hL0Pos hL0Lq
    simpa only [M, Lq] using hnear
  have hprincipalNe :
      DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ q) rho ≠ 0 := by
    intro hzero
    have hlt := hprincipal q rho hrhoPos hrhoLt hzero
    exact (not_lt_of_ge (by simpa only [L0] using hnearPrincipal)) hlt
  have hchiNe : chi ≠ 1 := by
    intro hchi
    subst chi
    exact hprincipalNe hchiZero
  have hchi : (chi ≠ 1 ∧
                DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) :=
    (isNonprincipalNontrivialLFunctionZero_iff chi rho).2
      ⟨hchiNe, hchiZero, hrhoPos, hrhoLt⟩
  have hnearShape :
      1 - 1 / ((Mshape : ℝ) ^ 2 * Lq) ≤ rho.re := by
    apply near_one_of_le_of_scale_le (one_le_two.trans hMshape)
      ((le_max_left Mshape Munique).trans (le_max_right Mprincipal _))
      hLqPos le_rfl
    simpa only [M, Lq] using hnear
  have hnearUnique :
      1 - 1 / ((Munique : ℝ) ^ 2 * Lq) ≤ rho.re := by
    apply near_one_of_le_of_scale_le (one_le_two.trans hMunique)
      ((le_max_right Mshape Munique).trans (le_max_right Mprincipal _))
      hLqPos le_rfl
    simpa only [M, Lq] using hnear
  have hshapeResult := hshape q chi rho hchi
    (by simpa only [Lq] using hnearShape)
  have hlabel : ∀ psi : DirichletCharacter ℂ q,
      (psi ≠ 1 ∧
        DirichletCharacter.completedLFunction psi.primitiveCharacter rho = 0) → psi = chi := by
    intro psi hpsi
    exact (hunique q chi psi rho rho hchi hpsi
      (by simpa only [Lq] using hnearUnique)
      (by simpa only [Lq] using hnearUnique)).1.symm
  have hprincipalRegularizedNe :
      DirichletCharacter.LFunctionTrivChar₁ q rho ≠ 0 := by
    rw [DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne hrhoOne]
    exact mul_ne_zero (sub_ne_zero.mpr hrhoOne) hprincipalNe
  have hchiMem : chi ∈
      Finset.univ.erase (1 : DirichletCharacter ℂ q) :=
    Finset.mem_erase.mpr ⟨hchiNe, Finset.mem_univ chi⟩
  have hotherNe : ∀ psi ∈
      (Finset.univ.erase (1 : DirichletCharacter ℂ q)).erase chi,
        DirichletCharacter.LFunction psi rho ≠ 0 := by
    intro psi hpsi
    have hpsiNeChi := Finset.ne_of_mem_erase hpsi
    have hpsiMem := Finset.mem_of_mem_erase hpsi
    have hpsiNeOne := Finset.ne_of_mem_erase hpsiMem
    intro hpsiZero
    have hpsiPred : (psi ≠ 1 ∧
                      DirichletCharacter.completedLFunction psi.primitiveCharacter rho = 0) :=
      (isNonprincipalNontrivialLFunctionZero_iff psi rho).2
        ⟨hpsiNeOne, hpsiZero, hrhoPos, hrhoLt⟩
    exact hpsiNeChi (hlabel psi hpsiPred)
  let G : ℂ → ℂ := fun z =>
    DirichletCharacter.LFunctionTrivChar₁ q z *
      ∏ psi ∈
        (Finset.univ.erase (1 : DirichletCharacter ℂ q)).erase chi,
          DirichletCharacter.LFunction psi z
  have hGAnalytic : AnalyticAt ℂ G rho := by
    apply ((DirichletCharacter.differentiable_LFunctionTrivChar₁ q).mul ?_).analyticAt
    apply Differentiable.fun_finsetProd
    intro psi hpsi
    exact DirichletCharacter.differentiable_LFunction
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hpsi))
  have hGNe : G rho ≠ 0 := by
    apply mul_ne_zero hprincipalRegularizedNe
    rw [Finset.prod_ne_zero_iff]
    exact hotherNe
  have hfactor : regularizedDirichletLFunctionProduct q =
      DirichletCharacter.LFunction chi * G := by
    funext z
    simp only [Pi.mul_apply]
    dsimp only [G, regularizedDirichletLFunctionProduct]
    rw [← Finset.mul_prod_erase
      (Finset.univ.erase (1 : DirichletCharacter ℂ q))
      (fun psi : DirichletCharacter ℂ q =>
        DirichletCharacter.LFunction psi z) hchiMem]
    ring
  have hchiAnalytic : AnalyticAt ℂ
      (DirichletCharacter.LFunction chi) rho :=
    (DirichletCharacter.differentiable_LFunction hchiNe).analyticAt rho
  have hchiFinite :
      analyticOrderAt (DirichletCharacter.LFunction chi) rho ≠ ⊤ := by
    intro htop
    have horder := hshapeResult.2.2
    simp [analyticOrderNatAt, htop] at horder
  have hGOrderZero : analyticOrderAt G rho = 0 :=
    hGAnalytic.analyticOrderAt_eq_zero.mpr hGNe
  have hGFinite : analyticOrderAt G rho ≠ ⊤ := by
    rw [hGOrderZero]
    simp
  have hGNatOrderZero : analyticOrderNatAt G rho = 0 := by
    simp [analyticOrderNatAt, hGOrderZero]
  have hproductOrder : analyticOrderNatAt
      (regularizedDirichletLFunctionProduct q) rho = 1 := by
    rw [hfactor, analyticOrderNatAt_mul hchiAnalytic hGAnalytic
      hchiFinite hGFinite, hshapeResult.2.2, hGNatOrderZero, add_zero]
  exact ⟨hproductOrder, chi, hchi, hshapeResult.1,
    hshapeResult.2.1, hshapeResult.2.2, hlabel⟩

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric

theorem exists_nat_regularizedDirichletLFunctionProduct_zero_eq :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q] (rho1 rho2 : ℂ),
        1 - 1 / ((M : ℝ) ^ 2 *
          Real.log ((q : ℝ) * (|rho1.im| + 2))) ≤ rho1.re →
          1 - 1 / ((M : ℝ) ^ 2 *
            Real.log ((q : ℝ) * (|rho2.im| + 2))) ≤ rho2.re →
            regularizedDirichletLFunctionProduct q rho1 = 0 →
              regularizedDirichletLFunctionProduct q rho2 = 0 →
                rho1 = rho2 := by
  obtain ⟨Mstructure, hMstructure, hstructure⟩ :=
    exists_nat_regularizedDirichletLFunctionProduct_zero_structure
  obtain ⟨Mpair, hMpair, hpair⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_character_eq_and_zero_eq
  let M := max Mstructure Mpair
  have hMtwo : 2 ≤ M := hMstructure.trans (le_max_left _ _)
  refine ⟨M, hMtwo, ?_⟩
  intro q _ rho1 rho2 hnear1 hnear2 hzero1 hzero2
  let L1 : ℝ := Real.log ((q : ℝ) * (|rho1.im| + 2))
  let L2 : ℝ := Real.log ((q : ℝ) * (|rho2.im| + 2))
  have hL1Pos : 0 < L1 := by
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two
        (by simpa [L1] using two_le_level_height (q := q) rho1.im))
  have hL2Pos : 0 < L2 := by
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two
        (by simpa [L2] using two_le_level_height (q := q) rho2.im))
  have hnearStructure1 :
      1 - 1 / ((Mstructure : ℝ) ^ 2 * L1) ≤ rho1.re := by
    apply near_one_of_le_of_scale_le (one_le_two.trans hMstructure)
      (le_max_left _ _) hL1Pos le_rfl
    simpa only [M, L1] using hnear1
  have hnearStructure2 :
      1 - 1 / ((Mstructure : ℝ) ^ 2 * L2) ≤ rho2.re := by
    apply near_one_of_le_of_scale_le (one_le_two.trans hMstructure)
      (le_max_left _ _) hL2Pos le_rfl
    simpa only [M, L2] using hnear2
  obtain ⟨_, chi1, hchi1, _⟩ := hstructure q rho1
    (by simpa only [L1] using hnearStructure1) hzero1
  obtain ⟨_, chi2, hchi2, _⟩ := hstructure q rho2
    (by simpa only [L2] using hnearStructure2) hzero2
  have hnearPair1 :
      1 - 1 / ((Mpair : ℝ) ^ 2 * L1) ≤ rho1.re := by
    apply near_one_of_le_of_scale_le (one_le_two.trans hMpair)
      (le_max_right _ _) hL1Pos le_rfl
    simpa only [M, L1] using hnear1
  have hnearPair2 :
      1 - 1 / ((Mpair : ℝ) ^ 2 * L2) ≤ rho2.re := by
    apply near_one_of_le_of_scale_le (one_le_two.trans hMpair)
      (le_max_right _ _) hL2Pos le_rfl
    simpa only [M, L2] using hnear2
  exact (hpair q chi1 chi2 rho1 rho2 hchi1 hchi2
    (by simpa only [L1] using hnearPair1)
    (by simpa only [L2] using hnearPair2)).2

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set
attribute [local instance] inducingEulerProductConductorNeZero

theorem norm_kernel_le_far
    {M q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
    {x T : ℝ} {rho : ℂ}
    (hM : 2 ≤ M) (hx : 4 ≤ x) (hT : 2 ≤ T)
    (hzero : DirichletCharacter.LFunction chi rho = 0 ∧
      0 < rho.re ∧ rho.re < 1)
    (hfar : rho.re < 1 - 1 / ((M : ℝ) ^ 2 *
      Real.log ((q : ℝ) * (T + 2)))) :
    ‖dirichletExplicitFormulaKernel x rho‖ ≤
      12 * x ^ (1 - 1 / ((M : ℝ) ^ 2 *
        Real.log ((q : ℝ) * (T + 2)))) / (1 + |rho.im|) := by
  let L : ℝ := Real.log ((q : ℝ) * (T + 2))
  let alpha : ℝ := 1 - 1 / ((M : ℝ) ^ 2 * L)
  let g : ℝ := |rho.im|
  have hxone : (1 : ℝ) ≤ x := by linarith
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hbeta0 : 0 ≤ rho.re := hzero.2.1.le
  have hLone : (1 : ℝ) ≤ L := by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hscale : (4 : ℝ) ≤ (q : ℝ) * (T + 2) := by
      nlinarith [mul_le_mul hq (show (4 : ℝ) ≤ T + 2 by linarith)
        (by norm_num : (0 : ℝ) ≤ 4) (by positivity : (0 : ℝ) ≤ q)]
    have hlogFour : (1 : ℝ) < Real.log 4 := by
      rw [Real.log_four_eq]
      nlinarith [Real.log_two_gt_d9]
    exact hlogFour.le.trans (Real.log_le_log (by norm_num) hscale)
  have hLpos : 0 < L := zero_lt_one.trans_le hLone
  have hMreal : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hMsq : (4 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hden : (4 : ℝ) ≤ (M : ℝ) ^ 2 * L := by
    nlinarith [mul_le_mul_of_nonneg_left hLone (sq_nonneg (M : ℝ))]
  have hinv : 1 / ((M : ℝ) ^ 2 * L) ≤ (1 / 4 : ℝ) := by
    exact one_div_le_one_div_of_le (by norm_num) hden
  have halpha : (1 / 2 : ℝ) ≤ alpha := by
    dsimp [alpha]
    linarith
  have hbetaAlpha : rho.re ≤ alpha := by
    simpa only [alpha, L] using hfar.le
  have hpow : x ^ rho.re ≤ x ^ alpha :=
    Real.rpow_le_rpow_of_exponent_le hxone hbetaAlpha
  have hpowOne : (1 : ℝ) ≤ x ^ rho.re := by
    calc
      (1 : ℝ) = x ^ (0 : ℝ) := (Real.rpow_zero x).symm
      _ ≤ x ^ rho.re := Real.rpow_le_rpow_of_exponent_le hxone hbeta0
  have halphaPow : 0 ≤ x ^ alpha := Real.rpow_nonneg hxpos.le alpha
  have hrhoNe : rho ≠ 0 := by
    intro hrho
    subst rho
    have := hzero.2.1
    norm_num at this
  have hnormrho : 0 < ‖rho‖ := norm_pos_iff.mpr hrhoNe
  have hquot :
      ‖dirichletExplicitFormulaKernel x rho‖ ≤
        (x ^ rho.re + 1) / ‖rho‖ := by
    rw [dirichletExplicitFormulaKernel_eq_cpow_sub_one_div hxpos hrhoNe,
      norm_div]
    apply div_le_div_of_nonneg_right _ hnormrho.le
    calc
      ‖(x : ℂ) ^ rho - 1‖ ≤ ‖(x : ℂ) ^ rho‖ + ‖(1 : ℂ)‖ :=
        norm_sub_le _ _
      _ = x ^ rho.re + 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos, norm_one]
  have hg0 : 0 ≤ g := abs_nonneg rho.im
  have hgden : 0 < 1 + g := by linarith
  apply (le_div_iff₀ hgden).2
  by_cases hbeta : rho.re ≤ 1 / 3
  · by_cases hgamma : g ≤ 1
    · have hkernel :=
        norm_dirichletExplicitFormulaKernel_le_rpow_mul_log hxone hbeta0
      have hlog6 : Real.log x ≤ 6 * x ^ (1 / 6 : ℝ) := by
        have h := Real.log_le_rpow_div hxpos.le
          (show (0 : ℝ) < 1 / 6 by norm_num)
        convert h using 1
        ring
      have hsum : rho.re + 1 / 6 ≤ alpha := by linarith
      have hpowsum : x ^ (rho.re + 1 / 6) ≤ x ^ alpha :=
        Real.rpow_le_rpow_of_exponent_le hxone hsum
      calc
        ‖dirichletExplicitFormulaKernel x rho‖ * (1 + g) ≤
            (x ^ rho.re * Real.log x) * (1 + g) :=
          mul_le_mul_of_nonneg_right hkernel (by linarith)
        _ ≤ (x ^ rho.re * (6 * x ^ (1 / 6 : ℝ))) * 2 := by
          gcongr
          linarith
        _ = 12 * x ^ (rho.re + 1 / 6) := by
          rw [show x ^ rho.re * (6 * x ^ (1 / 6 : ℝ)) * 2 =
            12 * (x ^ rho.re * x ^ (1 / 6 : ℝ)) by ring,
            ← Real.rpow_add hxpos]
        _ ≤ 12 * x ^ alpha :=
          mul_le_mul_of_nonneg_left hpowsum (by norm_num)
    · have hgOne : 1 < g := lt_of_not_ge hgamma
      have hgNorm : g ≤ ‖rho‖ := by
        simpa [g] using Complex.abs_im_le_norm rho
      have hdenLe : 1 + g ≤ 2 * ‖rho‖ := by nlinarith
      calc
        ‖dirichletExplicitFormulaKernel x rho‖ * (1 + g) ≤
            ((x ^ rho.re + 1) / ‖rho‖) * (1 + g) :=
          mul_le_mul_of_nonneg_right hquot (by linarith)
        _ ≤ ((x ^ rho.re + 1) / ‖rho‖) * (2 * ‖rho‖) := by gcongr
        _ = 2 * (x ^ rho.re + 1) := by field_simp [hnormrho.ne']
        _ ≤ 4 * x ^ rho.re := by nlinarith
        _ ≤ 12 * x ^ alpha := by nlinarith
  · have hbetaThird : 1 / 3 < rho.re := lt_of_not_ge hbeta
    have hreNorm : rho.re ≤ ‖rho‖ := by
      have hbetaPos : 0 < rho.re := by linarith
      simpa [abs_of_pos hbetaPos] using Complex.abs_re_le_norm rho
    have himNorm : g ≤ ‖rho‖ := by
      simpa [g] using Complex.abs_im_le_norm rho
    have hdenLe : 1 + g ≤ 4 * ‖rho‖ := by nlinarith
    calc
      ‖dirichletExplicitFormulaKernel x rho‖ * (1 + g) ≤
          ((x ^ rho.re + 1) / ‖rho‖) * (1 + g) :=
        mul_le_mul_of_nonneg_right hquot (by linarith)
      _ ≤ ((x ^ rho.re + 1) / ‖rho‖) * (4 * ‖rho‖) := by gcongr
      _ = 4 * (x ^ rho.re + 1) := by field_simp [hnormrho.ne']
      _ ≤ 8 * x ^ rho.re := by nlinarith
      _ ≤ 12 * x ^ alpha := by nlinarith

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set
attribute [local instance] inducingEulerProductConductorNeZero
attribute [local instance] inducingEulerProductConductorNeZero

theorem
    exists_nat_norm_dirichletExplicitFormulaKernel_le_or_exceptional :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (rho : ℂ),
          (DirichletCharacter.LFunction chi rho = 0 ∧
            0 < rho.re ∧ rho.re < 1) →
            ∀ x T : ℝ, 4 ≤ x → 2 ≤ T → T ≤ x → |rho.im| ≤ T →
              ‖dirichletExplicitFormulaKernel x rho‖ ≤
                    12 * x ^ (1 - 1 / ((M : ℝ) ^ 2 *
                      Real.log ((q : ℝ) * (T + 2)))) /
                        (1 + |rho.im|) ∨
                1 - 1 / ((M : ℝ) ^ 2 *
                    Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re ∧
                  regularizedDirichletLFunctionProduct q rho = 0 ∧
                    analyticOrderNatAt
                        (regularizedDirichletLFunctionProduct q) rho = 1 ∧
                      (∀ zeta : ℂ,
                        1 - 1 / ((M : ℝ) ^ 2 *
                            Real.log ((q : ℝ) * (|zeta.im| + 2))) ≤ zeta.re →
                          regularizedDirichletLFunctionProduct q zeta = 0 →
                            zeta = rho) ∧
                        ∃ psi : DirichletCharacter ℂ q,
                          (psi ≠ 1 ∧
                            DirichletCharacter.completedLFunction psi.primitiveCharacter rho = 0) ∧
                            chi = psi ∧ psi ^ 2 = 1 ∧ rho.im = 0 ∧
                              analyticOrderNatAt
                                  (DirichletCharacter.LFunction psi) rho = 1 ∧
                                ∀ eta : DirichletCharacter ℂ q,
                                  (DirichletCharacter.LFunction eta rho = 0 ∧
                                    0 < rho.re ∧ rho.re < 1) →
                                    eta = psi := by
  obtain ⟨Ms, hMs, hstructure⟩ :=
    exists_nat_regularizedDirichletLFunctionProduct_zero_structure
  obtain ⟨Mp, hMp, hprincipal⟩ :=
    exists_nat_principal_LFunction_openStrip_zero_re_lt
  obtain ⟨Mu, hMu, hunique⟩ :=
    exists_nat_regularizedDirichletLFunctionProduct_zero_eq
  let M : ℕ := max Ms (max Mp Mu)
  have hM : 2 ≤ M := hMs.trans (le_max_left _ _)
  refine ⟨M, hM, ?_⟩
  intro q _ chi rho hzero x T hx hT _hTx hheight
  let Lrho : ℝ := Real.log ((q : ℝ) * (|rho.im| + 2))
  let LT : ℝ := Real.log ((q : ℝ) * (T + 2))
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hheightPos : 0 < |rho.im| + 2 := by
    linarith [abs_nonneg rho.im]
  have hLrhoPos : 0 < Lrho := by
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two
        (by
          nlinarith [mul_le_mul hq
            (show (2 : ℝ) ≤ |rho.im| + 2 by
              linarith [abs_nonneg rho.im])
            (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ q)]))
  have hLrhoLT : Lrho ≤ LT := by
    dsimp [Lrho, LT]
    apply Real.log_le_log (mul_pos (by exact_mod_cast NeZero.pos q) hheightPos)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  by_cases hnear :
      1 - 1 / ((M : ℝ) ^ 2 * Lrho) ≤ rho.re
  · right
    have hrhoOne : rho ≠ 1 := by
      intro hrho
      have hre := congrArg Complex.re hrho
      norm_num at hre
      linarith [hzero.2.2]
    have hproduct : regularizedDirichletLFunctionProduct q rho = 0 :=
      (regularizedDirichletLFunctionProduct_eq_zero_iff q rho).2
        ⟨hrhoOne, chi, hzero.1⟩
    have hnearStructure :
        1 - 1 / ((Ms : ℝ) ^ 2 * Lrho) ≤ rho.re :=
      near_one_of_le_of_scale_le (one_le_two.trans hMs)
        (le_max_left _ _) hLrhoPos le_rfl hnear
    obtain ⟨hproductOrder, psi, hpsi, hpsiSq, him,
        hpsiOrder, hlabel⟩ :=
      hstructure q rho (by simpa [Lrho] using hnearStructure) hproduct
    let L0 : ℝ := Real.log (|rho.im| + 2)
    have hL0Pos : 0 < L0 := by
      exact Real.log_pos (by linarith [abs_nonneg rho.im])
    have hL0Lrho : L0 ≤ Lrho := by
      dsimp [L0, Lrho]
      exact Real.log_le_log hheightPos (by nlinarith)
    have hnearPrincipal :
        1 - 1 / ((Mp : ℝ) ^ 2 * L0) ≤ rho.re :=
      near_one_of_le_of_scale_le (one_le_two.trans hMp)
        ((le_max_left Mp Mu).trans (le_max_right Ms (max Mp Mu)))
        hL0Pos hL0Lrho hnear
    have hall : ∀ eta : DirichletCharacter ℂ q,
        (DirichletCharacter.LFunction eta rho = 0 ∧
          0 < rho.re ∧ rho.re < 1) → eta = psi := by
      intro eta heta
      by_cases hetaOne : eta = 1
      · subst eta
        have hlt := hprincipal q rho heta.2.1 heta.2.2 heta.1
        exact (not_lt_of_ge (by simpa [L0] using hnearPrincipal) hlt).elim
      · apply hlabel
        exact (isNonprincipalNontrivialLFunctionZero_iff eta rho).2
          ⟨hetaOne, heta.1, heta.2.1, heta.2.2⟩
    have hnearUniqueRho :
        1 - 1 / ((Mu : ℝ) ^ 2 * Lrho) ≤ rho.re :=
      near_one_of_le_of_scale_le (one_le_two.trans hMu)
        ((le_max_right Mp Mu).trans (le_max_right Ms (max Mp Mu)))
        hLrhoPos le_rfl hnear
    have hpoint : ∀ zeta : ℂ,
        1 - 1 / ((M : ℝ) ^ 2 *
            Real.log ((q : ℝ) * (|zeta.im| + 2))) ≤ zeta.re →
          regularizedDirichletLFunctionProduct q zeta = 0 →
            zeta = rho := by
      intro zeta hnearZeta hproductZeta
      let Lzeta : ℝ := Real.log ((q : ℝ) * (|zeta.im| + 2))
      have hLzetaPos : 0 < Lzeta := by
        exact (Real.log_pos one_lt_two).trans_le
          (Real.log_le_log zero_lt_two
            (by simpa [Lzeta] using two_le_level_height (q := q) zeta.im))
      have hnearUniqueZeta :
          1 - 1 / ((Mu : ℝ) ^ 2 * Lzeta) ≤ zeta.re :=
        near_one_of_le_of_scale_le (one_le_two.trans hMu)
          ((le_max_right Mp Mu).trans (le_max_right Ms (max Mp Mu)))
          hLzetaPos le_rfl (by simpa only [Lzeta] using hnearZeta)
      exact hunique q zeta rho
        (by simpa only [Lzeta] using hnearUniqueZeta)
        (by simpa only [Lrho] using hnearUniqueRho)
        hproductZeta hproduct
    exact ⟨by simpa only [Lrho] using hnear, hproduct, hproductOrder,
      hpoint, psi, hpsi, hall chi hzero, hpsiSq, him, hpsiOrder, hall⟩
  · left
    have hfarActual :
        rho.re < 1 - 1 / ((M : ℝ) ^ 2 * Lrho) :=
      lt_of_not_ge hnear
    have hMpos : (0 : ℝ) < M := by
      exact_mod_cast (show 0 < M by omega)
    have hdenLe : (M : ℝ) ^ 2 * Lrho ≤ (M : ℝ) ^ 2 * LT :=
      mul_le_mul_of_nonneg_left hLrhoLT (sq_nonneg (M : ℝ))
    have hinv : 1 / ((M : ℝ) ^ 2 * LT) ≤
        1 / ((M : ℝ) ^ 2 * Lrho) :=
      one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hMpos) hLrhoPos)
        hdenLe
    have hfarT :
        rho.re < 1 - 1 / ((M : ℝ) ^ 2 * LT) := by
      linarith
    simpa only [M, LT] using
      (norm_kernel_le_far (M := M) hM hx hT hzero
        (by simpa only [LT] using hfarT))

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set
attribute [local instance] inducingEulerProductConductorNeZero

@[simp]
theorem mem_dirichletNontrivialLFunctionZeroWindowFinset_iff
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
    {t : ℝ} {rho : ℂ} :
    rho ∈ dirichletNontrivialLFunctionZeroWindowFinset chi t ↔
      (DirichletCharacter.LFunction chi rho = 0 ∧
        0 < rho.re ∧ rho.re < 1) ∧
        |rho.im - t| ≤ 1 := by
  classical
  rw [dirichletNontrivialLFunctionZeroWindowFinset, Finset.mem_filter,
    mem_dirichletNontrivialLFunctionZerosFinset_iff]
  have hcutoff : 0 ≤ |t| + 1 := by linarith [abs_nonneg t]
  rw [abs_of_nonneg hcutoff]
  constructor
  · rintro ⟨⟨hzero, _⟩, hwindow⟩
    exact ⟨hzero, hwindow⟩
  · rintro ⟨hzero, hwindow⟩
    refine ⟨⟨hzero, ?_⟩, hwindow⟩
    calc
      |rho.im| = |(rho.im - t) + t| := by ring_nf
      _ ≤ |rho.im - t| + |t| := abs_add_le _ _
      _ ≤ 1 + |t| := by
        simpa [add_comm] using add_le_add_right hwindow |t|
      _ = |t| + 1 := add_comm _ _

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set

theorem sum_natCast_le_finsum_intCast
    {α : Type*} (S : Finset α) (m : α → ℕ) (D : α → ℤ)
    (hDfinite : D.support.Finite) (hDnonneg : 0 ≤ D)
    (hm : ∀ a ∈ S, (m a : ℤ) ≤ D a) :
    (∑ a ∈ S, (m a : ℝ)) ≤ ((∑ᶠ a, D a : ℤ) : ℝ) := by
  have hzeroFinite : (0 : α → ℤ).support.Finite := by simp
  have hzeroNonneg : (0 : α → ℤ) ≤ 0 := le_rfl
  have hpair := sum_natCast_le_finsum_intCast_pair
    S m D 0 hDfinite hzeroFinite hDnonneg hzeroNonneg
    (fun a ha => by simpa using hm a ha)
  simpa using hpair

theorem
    exists_nat_sum_dirichletNontrivialZeroWindowMultiplicity_of_isPrimitive_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ t : ℝ,
            (∑ rho ∈ dirichletNontrivialLFunctionZeroWindowFinset chi t,
              (analyticOrderNatAt
                (DirichletCharacter.LFunction chi) rho : ℝ)) ≤
              2 * (A : ℝ) *
                Real.log ((q : ℝ) * (|t| + 2)) := by
  obtain ⟨Ap, hAp, hp⟩ :=
    exists_nat_finsum_divisor_LFunction_radiusSix_le
  obtain ⟨Az, hAz, hz⟩ :=
    exists_nat_finsum_divisor_riemannZeta₁_radiusSix_le
  let A := max Ap Az
  refine ⟨A, hAp.trans (Nat.le_max_left Ap Az), ?_⟩
  intro q _ chi hchi t
  by_cases hqOne : q = 1
  · subst q
    have hchiOne : chi = 1 := Subsingleton.elim _ _
    subst chi
    let D : ℂ → ℤ :=
      MeromorphicOn.divisor riemannZeta₁
        (closedBall ((2 : ℂ) + t * I) 6)
    have hDfinite : D.support.Finite := by
      simpa [D] using divisor_riemannZeta₁_closedBall_support_finite
        ((2 : ℂ) + t * I) 6
    have hDnonneg : 0 ≤ D := by
      intro rho
      exact (divisor_riemannZeta₁_nonneg
        (closedBall ((2 : ℂ) + t * I) 6)) rho
    have hcoeff : ∀ rho ∈
        dirichletNontrivialLFunctionZeroWindowFinset
          (1 : DirichletCharacter ℂ 1) t,
        (analyticOrderNatAt
            (DirichletCharacter.LFunction
              (1 : DirichletCharacter ℂ 1)) rho : ℤ) ≤ D rho := by
      intro rho hrho
      obtain ⟨hzero, hheight⟩ :=
        mem_dirichletNontrivialLFunctionZeroWindowFinset_iff.mp hrho
      have hrhoOne : rho ≠ 1 := by
        intro hrho
        have hre := congrArg Complex.re hrho
        norm_num at hre
        linarith [hzero.2.2]
      have hdisk := IsDirichletNontrivialLFunctionZero.dist_two_add_mul_I_le_six
          hzero hheight
      have horder :=
        analyticOrderNatAt_LFunction_modOne_eq_riemannZeta₁_of_ne_one
          hrhoOne
      have hD : D rho = (analyticOrderNatAt riemannZeta₁ rho : ℤ) := by
        dsimp [D]
        exact divisor_riemannZeta₁_apply_eq_analyticOrderNatAt
          (mem_closedBall.mpr hdisk)
      rw [horder, hD]
    have hsubmass := sum_natCast_le_finsum_intCast
      (dirichletNontrivialLFunctionZeroWindowFinset
        (1 : DirichletCharacter ℂ 1) t)
      (fun rho => analyticOrderNatAt
        (DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ 1)) rho)
      D hDfinite hDnonneg hcoeff
    have hAzA : (Az : ℝ) ≤ A := by
      exact_mod_cast Nat.le_max_right Ap Az
    have hlogNonneg : 0 ≤ Real.log (|t| + 2) :=
      Real.log_nonneg (by linarith [abs_nonneg t])
    calc
      (∑ rho ∈ dirichletNontrivialLFunctionZeroWindowFinset
          (1 : DirichletCharacter ℂ 1) t,
        (analyticOrderNatAt
          (DirichletCharacter.LFunction
            (1 : DirichletCharacter ℂ 1)) rho : ℝ)) ≤
          ((∑ᶠ rho, D rho : ℤ) : ℝ) := hsubmass
      _ ≤ 2 * (Az : ℝ) * Real.log (|t| + 2) := by
        simpa [D] using hz t
      _ ≤ 2 * (A : ℝ) * Real.log (|t| + 2) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hAzA (by norm_num)) hlogNonneg
      _ = 2 * (A : ℝ) *
          Real.log (((1 : ℕ) : ℝ) * (|t| + 2)) := by simp
  · have hq : 1 < q := by
      have hqpos := NeZero.pos q
      omega
    have hchiNe : chi ≠ 1 :=
      character_ne_one_of_isPrimitive hq chi hchi
    let D : ℂ → ℤ :=
      MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
        (closedBall ((2 : ℂ) + t * I) 6)
    have hDfinite : D.support.Finite := by
      simpa [D] using divisor_LFunction_closedBall_support_finite
        hchiNe ((2 : ℂ) + t * I) 6
    have hDnonneg : 0 ≤ D := by
      intro rho
      exact (divisor_LFunction_nonneg hchiNe
        (closedBall ((2 : ℂ) + t * I) 6)) rho
    have hcoeff : ∀ rho ∈
        dirichletNontrivialLFunctionZeroWindowFinset chi t,
        (analyticOrderNatAt
            (DirichletCharacter.LFunction chi) rho : ℤ) ≤ D rho := by
      intro rho hrho
      obtain ⟨hzero, hheight⟩ :=
        mem_dirichletNontrivialLFunctionZeroWindowFinset_iff.mp hrho
      have hdisk := IsDirichletNontrivialLFunctionZero.dist_two_add_mul_I_le_six
          hzero hheight
      have hD : D rho =
          (analyticOrderNatAt
            (DirichletCharacter.LFunction chi) rho : ℤ) := by
        dsimp [D]
        exact divisor_LFunction_apply_eq_analyticOrderNatAt
          hchiNe (mem_closedBall.mpr hdisk)
      rw [hD]
    have hsubmass := sum_natCast_le_finsum_intCast
      (dirichletNontrivialLFunctionZeroWindowFinset chi t)
      (fun rho => analyticOrderNatAt
        (DirichletCharacter.LFunction chi) rho)
      D hDfinite hDnonneg hcoeff
    have hApA : (Ap : ℝ) ≤ A := by
      exact_mod_cast Nat.le_max_left Ap Az
    have hqReal : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hscale : (1 : ℝ) ≤ (q : ℝ) * (|t| + 2) := by
      nlinarith [mul_le_mul hqReal
        (show (1 : ℝ) ≤ |t| + 2 by linarith [abs_nonneg t])
        (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ q)]
    have hlogNonneg :
        0 ≤ Real.log ((q : ℝ) * (|t| + 2)) :=
      Real.log_nonneg hscale
    calc
      (∑ rho ∈ dirichletNontrivialLFunctionZeroWindowFinset chi t,
        (analyticOrderNatAt
          (DirichletCharacter.LFunction chi) rho : ℝ)) ≤
          ((∑ᶠ rho, D rho : ℤ) : ℝ) := hsubmass
      _ ≤ 2 * (Ap : ℝ) *
          Real.log ((q : ℝ) * (|t| + 2)) := by
        simpa [D] using hp q hq chi hchi t
      _ ≤ 2 * (A : ℝ) *
          Real.log ((q : ℝ) * (|t| + 2)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hApA (by norm_num)) hlogNonneg

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set
attribute [local instance] inducingEulerProductConductorNeZero

noncomputable def dirichletNontrivialZeroReciprocalMultiplicitySum
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (T : ℝ) : ℝ :=
  ∑ rho ∈ dirichletNontrivialLFunctionZerosFinset chi T,
    (analyticOrderNatAt
      (DirichletCharacter.LFunction chi) rho : ℝ) /
        (1 + |rho.im|)

theorem
    dirichletNontrivialZeroReciprocalMultiplicitySum_eq_inducingPrimitive
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) (T : ℝ) :
    dirichletNontrivialZeroReciprocalMultiplicitySum chi T =
      dirichletNontrivialZeroReciprocalMultiplicitySum
        chi.primitiveCharacter T := by
  classical
  rw [dirichletNontrivialZeroReciprocalMultiplicitySum,
    dirichletNontrivialZeroReciprocalMultiplicitySum,
    dirichletNontrivialLFunctionZerosFinset_eq_inducingPrimitive chi T]
  apply Finset.sum_congr rfl
  intro rho hrho
  have hzero :=
    (mem_dirichletNontrivialLFunctionZerosFinset_iff.mp hrho).1
  have hrhoOne : rho ≠ 1 := by
    intro hrho
    have hre := congrArg Complex.re hrho
    norm_num at hre
    linarith [hzero.2.2]
  rw [analyticOrderNatAt_LFunction_eq_inducingPrimitive_of_re_pos_of_guard
    chi (.inr hrhoOne) hzero.2.1]

theorem sum_range_inv_nat_add_one_eq_harmonic (N : ℕ) :
    (∑ n ∈ Finset.range N, (((n + 1 : ℕ) : ℝ))⁻¹) =
      (harmonic N : ℝ) := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

theorem
    exists_nat_dirichletNontrivialZeroReciprocalMultiplicitySum_le_of_isPrimitive :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ T : ℝ, 2 ≤ T →
            dirichletNontrivialZeroReciprocalMultiplicitySum chi T ≤
              8 * (A : ℝ) *
                Real.log ((q : ℝ) * (T + 2)) ^ 2 := by
  obtain ⟨A, hA, hwindow⟩ :=
    exists_nat_sum_dirichletNontrivialZeroWindowMultiplicity_of_isPrimitive_le
  refine ⟨A, hA, ?_⟩
  intro q _ chi hchi T hT
  let S := dirichletNontrivialLFunctionZerosFinset chi T
  let N := ⌊T⌋₊ + 1
  let L := Real.log ((q : ℝ) * (T + 2))
  let g : ℂ → ℕ := fun rho => ⌊|rho.im|⌋₊
  let m : ℂ → ℝ := fun rho =>
    analyticOrderNatAt (DirichletCharacter.LFunction chi) rho
  have hT0 : 0 ≤ T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hq
  have hscaleFour : (4 : ℝ) ≤ (q : ℝ) * (T + 2) := by
    nlinarith [mul_le_mul hq
      (show (4 : ℝ) ≤ T + 2 by linarith)
      (by norm_num : (0 : ℝ) ≤ 4) hq0]
  have hLOne : (1 : ℝ) ≤ L := by
    have hlogFour : (1 : ℝ) < Real.log 4 := by
      rw [Real.log_four_eq]
      nlinarith [Real.log_two_gt_d9]
    exact hlogFour.le.trans
      (Real.log_le_log (by norm_num) (by simpa [L] using hscaleFour))
  have hmaps : ∀ rho ∈ S, g rho ∈ Finset.range N := by
    intro rho hrho
    have hheight :=
      (mem_dirichletNontrivialLFunctionZerosFinset_iff.mp hrho).2
    rw [abs_of_nonneg hT0] at hheight
    rw [Finset.mem_range]
    have hfloor : ⌊|rho.im|⌋₊ ≤ ⌊T⌋₊ :=
      Nat.floor_mono hheight
    simpa [g, N] using Nat.lt_succ_of_le hfloor
  have hnT : ∀ n ∈ Finset.range N, (n : ℝ) ≤ T := by
    intro n hn
    have hnNat : n ≤ ⌊T⌋₊ := by
      simpa [N] using Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    exact (Nat.cast_le.mpr hnNat).trans (Nat.floor_le hT0)
  have hwindowScale : ∀ n ∈ Finset.range N,
      Real.log ((q : ℝ) * ((n : ℝ) + 2)) ≤ L := by
    intro n hn
    have hn := hnT n hn
    dsimp [L]
    apply Real.log_le_log (mul_pos (by linarith) (by positivity))
    exact mul_le_mul_of_nonneg_left (by linarith) hq0
  have hfiberMass : ∀ n ∈ Finset.range N,
      (∑ rho ∈ S with g rho = n, m rho) ≤
        4 * (A : ℝ) * L := by
    intro n hn
    let F := S.filter fun rho => g rho = n
    let Fplus := F.filter fun rho => 0 ≤ rho.im
    let Fminus := F.filter fun rho => ¬ 0 ≤ rho.im
    have hplusSubset : Fplus ⊆
        dirichletNontrivialLFunctionZeroWindowFinset chi (n : ℝ) := by
      intro rho hrho
      have hrho' := Finset.mem_filter.mp hrho
      have hF := Finset.mem_filter.mp hrho'.1
      have hzero :=
        (mem_dirichletNontrivialLFunctionZerosFinset_iff.mp hF.1).1
      have hfloor := hF.2
      have him := hrho'.2
      have hlower : (n : ℝ) ≤ |rho.im| := by
        rw [← hfloor]
        exact Nat.floor_le (abs_nonneg rho.im)
      have hupper : |rho.im| < (n : ℝ) + 1 := by
        have h := Nat.lt_floor_add_one |rho.im|
        have hfloor' : ⌊|rho.im|⌋₊ = n := by
          simpa [g] using hfloor
        rw [hfloor'] at h
        simpa using h
      rw [mem_dirichletNontrivialLFunctionZeroWindowFinset_iff]
      refine ⟨hzero, ?_⟩
      rw [abs_of_nonneg him] at hlower hupper
      rw [abs_le]
      constructor <;> linarith
    have hminusSubset : Fminus ⊆
        dirichletNontrivialLFunctionZeroWindowFinset chi (-(n : ℝ)) := by
      intro rho hrho
      have hrho' := Finset.mem_filter.mp hrho
      have hF := Finset.mem_filter.mp hrho'.1
      have hzero :=
        (mem_dirichletNontrivialLFunctionZerosFinset_iff.mp hF.1).1
      have hfloor := hF.2
      have him : rho.im ≤ 0 := le_of_not_ge hrho'.2
      have hlower : (n : ℝ) ≤ |rho.im| := by
        rw [← hfloor]
        exact Nat.floor_le (abs_nonneg rho.im)
      have hupper : |rho.im| < (n : ℝ) + 1 := by
        have h := Nat.lt_floor_add_one |rho.im|
        have hfloor' : ⌊|rho.im|⌋₊ = n := by
          simpa [g] using hfloor
        rw [hfloor'] at h
        simpa using h
      rw [mem_dirichletNontrivialLFunctionZeroWindowFinset_iff]
      refine ⟨hzero, ?_⟩
      rw [abs_of_nonpos him] at hlower hupper
      rw [abs_le]
      constructor <;> linarith
    have hplus : (∑ rho ∈ Fplus, m rho) ≤
        ∑ rho ∈ dirichletNontrivialLFunctionZeroWindowFinset chi (n : ℝ),
          m rho :=
      Finset.sum_le_sum_of_subset_of_nonneg hplusSubset
        (fun rho _ _ => by simp [m])
    have hminus : (∑ rho ∈ Fminus, m rho) ≤
        ∑ rho ∈
          dirichletNontrivialLFunctionZeroWindowFinset chi (-(n : ℝ)),
            m rho :=
      Finset.sum_le_sum_of_subset_of_nonneg hminusSubset
        (fun rho _ _ => by simp [m])
    have hwindowPlus := hwindow q chi hchi (n : ℝ)
    have hwindowMinus := hwindow q chi hchi (-(n : ℝ))
    have hlog := hwindowScale n hn
    have hwindowPlus' :
        (∑ rho ∈
            dirichletNontrivialLFunctionZeroWindowFinset chi (n : ℝ),
          m rho) ≤
          2 * (A : ℝ) *
            Real.log ((q : ℝ) * ((n : ℝ) + 2)) := by
      simpa [m, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity)] using
        hwindowPlus
    have hplusBound : (∑ rho ∈ Fplus, m rho) ≤
        2 * (A : ℝ) * L := by
      exact hplus.trans (hwindowPlus'.trans
        (mul_le_mul_of_nonneg_left hlog (by positivity)))
    have hminusBound : (∑ rho ∈ Fminus, m rho) ≤
        2 * (A : ℝ) * L := by
      have hwindowMinus' :
          (∑ rho ∈
              dirichletNontrivialLFunctionZeroWindowFinset chi (-(n : ℝ)),
            m rho) ≤
            2 * (A : ℝ) *
              Real.log ((q : ℝ) * ((n : ℝ) + 2)) := by
        simpa [m, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity)] using
          hwindowMinus
      exact hminus.trans (hwindowMinus'.trans
        (mul_le_mul_of_nonneg_left hlog (by positivity)))
    have hsplit := Finset.sum_filter_add_sum_filter_not
      F (fun rho => 0 ≤ rho.im) m
    change (∑ rho ∈ F, m rho) ≤ 4 * (A : ℝ) * L
    rw [← hsplit]
    linarith
  have hfiberWeight : ∀ n ∈ Finset.range N,
      (∑ rho ∈ S with g rho = n,
        m rho / (1 + |rho.im|)) ≤
          (4 * (A : ℝ) * L) * (((n + 1 : ℕ) : ℝ))⁻¹ := by
    intro n hn
    calc
      (∑ rho ∈ S with g rho = n,
          m rho / (1 + |rho.im|)) ≤
          ∑ rho ∈ S with g rho = n,
            m rho * (((n + 1 : ℕ) : ℝ))⁻¹ := by
        apply Finset.sum_le_sum
        intro rho hrho
        have hfloor := (Finset.mem_filter.mp hrho).2
        have hnle : (n : ℝ) ≤ |rho.im| := by
          rw [← hfloor]
          exact Nat.floor_le (abs_nonneg rho.im)
        have hden : ((n + 1 : ℕ) : ℝ) ≤ 1 + |rho.im| := by
          norm_num only [Nat.cast_add, Nat.cast_one]
          linarith
        have hinv : (1 + |rho.im|)⁻¹ ≤
            (((n + 1 : ℕ) : ℝ))⁻¹ := by
          simpa [one_div] using one_div_le_one_div_of_le
            (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hden
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (∑ rho ∈ S with g rho = n, m rho) *
          (((n + 1 : ℕ) : ℝ))⁻¹ := by
        rw [Finset.sum_mul]
      _ ≤ (4 * (A : ℝ) * L) * (((n + 1 : ℕ) : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right (hfiberMass n hn) (by positivity)
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := S) (t := Finset.range N) (g := g) hmaps
    (fun rho => m rho / (1 + |rho.im|))
  have hNreal : (N : ℝ) ≤ T + 1 := by
    dsimp [N]
    norm_num only [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hT0]
  have hNpos : (0 : ℝ) < N := by positivity
  have hNscale : (N : ℝ) ≤ (q : ℝ) * (T + 2) := by
    calc
      (N : ℝ) ≤ T + 1 := hNreal
      _ ≤ T + 2 := by linarith
      _ = 1 * (T + 2) := by ring
      _ ≤ (q : ℝ) * (T + 2) :=
        mul_le_mul hq le_rfl (by linarith) (by norm_num)
  have hlogN : Real.log N ≤ L := by
    simpa [L] using Real.log_le_log hNpos hNscale
  have hharmonic : (harmonic N : ℝ) ≤ 2 * L := by
    have hbase := harmonic_le_one_add_log N
    linarith
  rw [dirichletNontrivialZeroReciprocalMultiplicitySum]
  change (∑ rho ∈ S, m rho / (1 + |rho.im|)) ≤ _
  rw [← hfiber]
  calc
    (∑ n ∈ Finset.range N,
        ∑ rho ∈ S with g rho = n,
          m rho / (1 + |rho.im|)) ≤
        ∑ n ∈ Finset.range N,
          (4 * (A : ℝ) * L) * (((n + 1 : ℕ) : ℝ))⁻¹ :=
      Finset.sum_le_sum hfiberWeight
    _ = (4 * (A : ℝ) * L) * (harmonic N : ℝ) := by
      rw [← Finset.mul_sum, sum_range_inv_nat_add_one_eq_harmonic]
    _ ≤ (4 * (A : ℝ) * L) * (2 * L) :=
      mul_le_mul_of_nonneg_left hharmonic (by positivity)
    _ = 8 * (A : ℝ) * L ^ 2 := by ring
    _ = 8 * (A : ℝ) *
        Real.log ((q : ℝ) * (T + 2)) ^ 2 := rfl

theorem exists_nat_dirichletNontrivialZeroReciprocalMultiplicitySum_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (T : ℝ), 2 ≤ T →
          dirichletNontrivialZeroReciprocalMultiplicitySum chi T ≤
            8 * (A : ℝ) *
              Real.log ((q : ℝ) * (T + 2)) ^ 2 := by
  obtain ⟨A, hA, hprimitive⟩ :=
    exists_nat_dirichletNontrivialZeroReciprocalMultiplicitySum_le_of_isPrimitive
  refine ⟨A, hA, ?_⟩
  intro q _ chi T hT
  have hbase := hprimitive chi.conductor chi.primitiveCharacter
    chi.primitiveCharacter_isPrimitive T hT
  have hdqNat : chi.conductor ≤ q :=
    Nat.le_of_dvd (NeZero.pos q) chi.conductor_dvd_level
  have hdq : (chi.conductor : ℝ) ≤ q := by exact_mod_cast hdqNat
  have hTpos : 0 < T + 2 := by linarith
  have hdpos : (0 : ℝ) < chi.conductor := by
    exact_mod_cast NeZero.pos chi.conductor
  have hscale : (chi.conductor : ℝ) * (T + 2) ≤
      (q : ℝ) * (T + 2) :=
    mul_le_mul_of_nonneg_right hdq hTpos.le
  have hlog :
      Real.log ((chi.conductor : ℝ) * (T + 2)) ≤
        Real.log ((q : ℝ) * (T + 2)) :=
    Real.log_le_log (mul_pos hdpos hTpos) hscale
  have hleftNonneg :
      0 ≤ Real.log ((chi.conductor : ℝ) * (T + 2)) := by
    apply Real.log_nonneg
    nlinarith [mul_le_mul (show (1 : ℝ) ≤ chi.conductor by
      exact_mod_cast NeZero.pos chi.conductor)
      (show (1 : ℝ) ≤ T + 2 by linarith)
      (by norm_num : (0 : ℝ) ≤ 1)
      (by positivity : (0 : ℝ) ≤ chi.conductor)]
  have hrightNonneg : 0 ≤ Real.log ((q : ℝ) * (T + 2)) :=
    hleftNonneg.trans hlog
  have hsquare :
      Real.log ((chi.conductor : ℝ) * (T + 2)) ^ 2 ≤
        Real.log ((q : ℝ) * (T + 2)) ^ 2 :=
    sq_le_sq₀ hleftNonneg hrightNonneg |>.2 hlog
  rw [dirichletNontrivialZeroReciprocalMultiplicitySum_eq_inducingPrimitive
    chi T]
  exact hbase.trans
    (mul_le_mul_of_nonneg_left hsquare (by positivity))

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex
attribute [local instance] inducingEulerProductConductorNeZero

noncomputable def dirichletExceptionalLFunctionZerosFinset
    (M : ℕ) {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (T : ℝ) : Finset ℂ := by
  classical
  exact (dirichletNontrivialLFunctionZerosFinset chi T).filter
    (fun rho : ℂ =>
      (1 - 1 / ((M : ℝ) ^ 2 *
           Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re ∧
         regularizedDirichletLFunctionProduct q rho = 0 ∧
           analyticOrderNatAt
               (regularizedDirichletLFunctionProduct q) rho = 1 ∧
             (∀ zeta : ℂ,
               1 - 1 / ((M : ℝ) ^ 2 *
                   Real.log ((q : ℝ) * (|zeta.im| + 2))) ≤ zeta.re →
                 regularizedDirichletLFunctionProduct q zeta = 0 →
                   zeta = rho) ∧
               ∃ psi : DirichletCharacter ℂ q,
                 (psi ≠ 1 ∧
                    DirichletCharacter.completedLFunction psi.primitiveCharacter rho = 0) ∧
                   chi = psi ∧ psi ^ 2 = 1 ∧ rho.im = 0 ∧
                     analyticOrderNatAt
                         (DirichletCharacter.LFunction psi) rho = 1 ∧
                       ∀ eta : DirichletCharacter ℂ q,
                         (DirichletCharacter.LFunction eta rho = 0 ∧
                            0 < rho.re ∧ rho.re < 1) →
                           eta = psi))

noncomputable def dirichletNonexceptionalLFunctionZerosFinset
    (M : ℕ) {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (T : ℝ) : Finset ℂ := by
  classical
  exact (dirichletNontrivialLFunctionZerosFinset chi T).filter
    fun rho =>
      ¬ (1 - 1 / ((M : ℝ) ^ 2 *
             Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re ∧
           regularizedDirichletLFunctionProduct q rho = 0 ∧
             analyticOrderNatAt
                 (regularizedDirichletLFunctionProduct q) rho = 1 ∧
               (∀ zeta : ℂ,
                 1 - 1 / ((M : ℝ) ^ 2 *
                     Real.log ((q : ℝ) * (|zeta.im| + 2))) ≤ zeta.re →
                   regularizedDirichletLFunctionProduct q zeta = 0 →
                     zeta = rho) ∧
                 ∃ psi : DirichletCharacter ℂ q,
                   (psi ≠ 1 ∧
                      DirichletCharacter.completedLFunction psi.primitiveCharacter rho = 0) ∧
                     chi = psi ∧ psi ^ 2 = 1 ∧ rho.im = 0 ∧
                       analyticOrderNatAt
                           (DirichletCharacter.LFunction psi) rho = 1 ∧
                         ∀ eta : DirichletCharacter ℂ q,
                           (DirichletCharacter.LFunction eta rho = 0 ∧
                              0 < rho.re ∧ rho.re < 1) →
                             eta = psi)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex
attribute [local instance] inducingEulerProductConductorNeZero
attribute [local instance] inducingEulerProductConductorNeZero

@[simp]
theorem mem_dirichletExceptionalLFunctionZerosFinset_iff
    {M q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
    {T : ℝ} {rho : ℂ} :
    rho ∈ dirichletExceptionalLFunctionZerosFinset M chi T ↔
      (DirichletCharacter.LFunction chi rho = 0 ∧
        0 < rho.re ∧ rho.re < 1) ∧
        |rho.im| ≤ |T| ∧
          (1 - 1 / ((M : ℝ) ^ 2 *
              Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re ∧
            regularizedDirichletLFunctionProduct q rho = 0 ∧
              analyticOrderNatAt
                  (regularizedDirichletLFunctionProduct q) rho = 1 ∧
                (∀ zeta : ℂ,
                  1 - 1 / ((M : ℝ) ^ 2 *
                      Real.log ((q : ℝ) * (|zeta.im| + 2))) ≤ zeta.re →
                    regularizedDirichletLFunctionProduct q zeta = 0 →
                      zeta = rho) ∧
                  ∃ psi : DirichletCharacter ℂ q,
                    (psi ≠ 1 ∧
                       DirichletCharacter.completedLFunction psi.primitiveCharacter rho = 0) ∧
                      chi = psi ∧ psi ^ 2 = 1 ∧ rho.im = 0 ∧
                        analyticOrderNatAt
                            (DirichletCharacter.LFunction psi) rho = 1 ∧
                          ∀ eta : DirichletCharacter ℂ q,
                            (DirichletCharacter.LFunction eta rho = 0 ∧
                               0 < rho.re ∧ rho.re < 1) →
                              eta = psi) := by
  classical
  rw [dirichletExceptionalLFunctionZerosFinset, Finset.mem_filter,
    mem_dirichletNontrivialLFunctionZerosFinset_iff, and_assoc]

@[simp]
theorem mem_dirichletNonexceptionalLFunctionZerosFinset_iff
    {M q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
    {T : ℝ} {rho : ℂ} :
    rho ∈ dirichletNonexceptionalLFunctionZerosFinset M chi T ↔
      (DirichletCharacter.LFunction chi rho = 0 ∧
        0 < rho.re ∧ rho.re < 1) ∧
        |rho.im| ≤ |T| ∧
          ¬ (1 - 1 / ((M : ℝ) ^ 2 *
              Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re ∧
            regularizedDirichletLFunctionProduct q rho = 0 ∧
              analyticOrderNatAt
                  (regularizedDirichletLFunctionProduct q) rho = 1 ∧
                (∀ zeta : ℂ,
                  1 - 1 / ((M : ℝ) ^ 2 *
                      Real.log ((q : ℝ) * (|zeta.im| + 2))) ≤ zeta.re →
                    regularizedDirichletLFunctionProduct q zeta = 0 →
                      zeta = rho) ∧
                  ∃ psi : DirichletCharacter ℂ q,
                    (psi ≠ 1 ∧
                       DirichletCharacter.completedLFunction psi.primitiveCharacter rho = 0) ∧
                      chi = psi ∧ psi ^ 2 = 1 ∧ rho.im = 0 ∧
                        analyticOrderNatAt
                            (DirichletCharacter.LFunction psi) rho = 1 ∧
                          ∀ eta : DirichletCharacter ℂ q,
                            (DirichletCharacter.LFunction eta rho = 0 ∧
                               0 < rho.re ∧ rho.re < 1) →
                              eta = psi) := by
  classical
  rw [dirichletNonexceptionalLFunctionZerosFinset, Finset.mem_filter,
    mem_dirichletNontrivialLFunctionZerosFinset_iff, and_assoc]

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex

noncomputable def dirichletExceptionalZeroKernelSum
    (M : ℕ) {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (x T : ℝ) : ℂ :=
  ∑ rho ∈ dirichletExceptionalLFunctionZerosFinset M chi T,
    (analyticOrderNatAt
      (DirichletCharacter.LFunction chi) rho : ℂ) *
        dirichletExplicitFormulaKernel x rho

noncomputable def dirichletNonexceptionalZeroKernelSum
    (M : ℕ) {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (x T : ℝ) : ℂ :=
  ∑ rho ∈ dirichletNonexceptionalLFunctionZerosFinset M chi T,
    (analyticOrderNatAt
      (DirichletCharacter.LFunction chi) rho : ℂ) *
        dirichletExplicitFormulaKernel x rho

theorem card_dirichletExceptionalLFunctionZerosFinset_le_one
    (M : ℕ) {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (T : ℝ) :
    (dirichletExceptionalLFunctionZerosFinset M chi T).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro rho hrho zeta hzeta
  have hr :=
    (mem_dirichletExceptionalLFunctionZerosFinset_iff.mp hrho).2.2
  have hz :=
    (mem_dirichletExceptionalLFunctionZerosFinset_iff.mp hzeta).2.2
  exact (hr.2.2.2.1 zeta hz.1 hz.2.1).symm

theorem
    exists_nat_exceptional_card_le_one_and_norm_nonexceptionalZeroKernelSum_le :
    ∃ M A : ℕ, 2 ≤ M ∧ 37 ≤ A ∧
      (∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (T : ℝ),
          (dirichletExceptionalLFunctionZerosFinset M chi T).card ≤ 1) ∧
        ∀ (q : ℕ) [NeZero q]
          (chi : DirichletCharacter ℂ q) (x T : ℝ),
            4 ≤ x → 2 ≤ T → T ≤ x →
              ‖dirichletNonexceptionalZeroKernelSum M chi x T‖ ≤
                96 * (A : ℝ) *
                  x ^ (1 - 1 / ((M : ℝ) ^ 2 *
                    Real.log ((q : ℝ) * (T + 2)))) *
                      Real.log ((q : ℝ) * (T + 2)) ^ 2 := by
  classical
  obtain ⟨M, hM, hpointwise⟩ :=
    exists_nat_norm_dirichletExplicitFormulaKernel_le_or_exceptional
  obtain ⟨A, hA, hreciprocal⟩ :=
    exists_nat_dirichletNontrivialZeroReciprocalMultiplicitySum_le
  refine ⟨M, A, hM, hA,
    fun q _ chi T =>
      card_dirichletExceptionalLFunctionZerosFinset_le_one M chi T, ?_⟩
  intro q _ chi x T hx hT hTx
  let alpha : ℝ := 1 - 1 / ((M : ℝ) ^ 2 *
    Real.log ((q : ℝ) * (T + 2)))
  let C : ℝ := 12 * x ^ alpha
  let w : ℂ → ℝ := fun rho =>
    (analyticOrderNatAt
      (DirichletCharacter.LFunction chi) rho : ℝ) /
        (1 + |rho.im|)
  have hT0 : 0 ≤ T := by linarith
  have hC0 : 0 ≤ C := by positivity
  have hsubset :
      dirichletNonexceptionalLFunctionZerosFinset M chi T ⊆
        dirichletNontrivialLFunctionZerosFinset chi T := by
    intro rho hrho
    rw [dirichletNonexceptionalLFunctionZerosFinset] at hrho
    exact (Finset.mem_filter.mp hrho).1
  have hsumSubset :
      (∑ rho ∈ dirichletNonexceptionalLFunctionZerosFinset M chi T,
          w rho) ≤
        ∑ rho ∈ dirichletNontrivialLFunctionZerosFinset chi T,
          w rho :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun rho _ _ => div_nonneg (Nat.cast_nonneg _)
        (add_nonneg zero_le_one (abs_nonneg _)))
  have hterm : ∀ rho ∈
      dirichletNonexceptionalLFunctionZerosFinset M chi T,
      ‖(analyticOrderNatAt
          (DirichletCharacter.LFunction chi) rho : ℂ) *
            dirichletExplicitFormulaKernel x rho‖ ≤ C * w rho := by
    intro rho hrho
    obtain ⟨hzero, hheight, hnotExceptional⟩ :=
      mem_dirichletNonexceptionalLFunctionZerosFinset_iff.mp hrho
    have hheight' : |rho.im| ≤ T := by
      simpa [abs_of_nonneg hT0] using hheight
    have hsplit := hpointwise q chi rho hzero x T hx hT hTx hheight'
    have hkernel :
        ‖dirichletExplicitFormulaKernel x rho‖ ≤
          12 * x ^ alpha / (1 + |rho.im|) := by
      rcases hsplit with hbound | hexceptional
      · simpa only [alpha] using hbound
      · exact (hnotExceptional hexceptional).elim
    rw [norm_mul, Complex.norm_natCast]
    calc
      (analyticOrderNatAt
          (DirichletCharacter.LFunction chi) rho : ℝ) *
            ‖dirichletExplicitFormulaKernel x rho‖ ≤
          (analyticOrderNatAt
            (DirichletCharacter.LFunction chi) rho : ℝ) *
              (12 * x ^ alpha / (1 + |rho.im|)) :=
        mul_le_mul_of_nonneg_left hkernel (by positivity)
      _ = C * w rho := by
        dsimp [C, w]
        ring
  have hreciprocalBound := hreciprocal q chi T hT
  calc
    _ ≤ ∑ rho ∈ dirichletNonexceptionalLFunctionZerosFinset M chi T,
        C * w rho := norm_sum_le_of_le _ hterm
    _ = C *
        ∑ rho ∈ dirichletNonexceptionalLFunctionZerosFinset M chi T,
          w rho := by rw [Finset.mul_sum]
    _ ≤ C *
        ∑ rho ∈ dirichletNontrivialLFunctionZerosFinset chi T,
          w rho := mul_le_mul_of_nonneg_left hsumSubset hC0
    _ = C * dirichletNontrivialZeroReciprocalMultiplicitySum chi T := by
      rw [dirichletNontrivialZeroReciprocalMultiplicitySum]
    _ ≤ C * (8 * (A : ℝ) *
        Real.log ((q : ℝ) * (T + 2)) ^ 2) :=
      mul_le_mul_of_nonneg_left hreciprocalBound hC0
    _ = 96 * (A : ℝ) *
        x ^ (1 - 1 / ((M : ℝ) ^ 2 *
          Real.log ((q : ℝ) * (T + 2)))) *
            Real.log ((q : ℝ) * (T + 2)) ^ 2 := by
      dsimp [C, alpha]
      ring

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex
attribute [local instance] inducingEulerProductConductorNeZero

theorem dirichletNontrivialZeroKernelSum_eq_nonexceptional_add_exceptional
    (M : ℕ) {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (x T : ℝ) :
    dirichletNontrivialZeroKernelSum chi x T =
      dirichletNonexceptionalZeroKernelSum M chi x T +
        dirichletExceptionalZeroKernelSum M chi x T := by
  classical
  rw [dirichletNontrivialZeroKernelSum,
    dirichletNonexceptionalZeroKernelSum,
    dirichletExceptionalZeroKernelSum,
    dirichletNonexceptionalLFunctionZerosFinset,
    dirichletExceptionalLFunctionZerosFinset]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (dirichletNontrivialLFunctionZerosFinset chi T)
    (fun (rho : ℂ) =>
      (1 - 1 / ((M : ℝ) ^ 2 *
          Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re ∧
        regularizedDirichletLFunctionProduct q rho = 0 ∧
          analyticOrderNatAt
              (regularizedDirichletLFunctionProduct q) rho = 1 ∧
            (∀ zeta : ℂ,
              1 - 1 / ((M : ℝ) ^ 2 *
                  Real.log ((q : ℝ) * (|zeta.im| + 2))) ≤ zeta.re →
                regularizedDirichletLFunctionProduct q zeta = 0 →
                  zeta = rho) ∧
              ∃ psi : DirichletCharacter ℂ q,
                (psi ≠ 1 ∧
                   DirichletCharacter.completedLFunction psi.primitiveCharacter rho = 0) ∧
                  chi = psi ∧ psi ^ 2 = 1 ∧ rho.im = 0 ∧
                    analyticOrderNatAt
                        (DirichletCharacter.LFunction psi) rho = 1 ∧
                      ∀ eta : DirichletCharacter ℂ q,
                        (DirichletCharacter.LFunction eta rho = 0 ∧
                           0 < rho.re ∧ rho.re < 1) →
                          eta = psi))
    (fun rho =>
      (analyticOrderNatAt
        (DirichletCharacter.LFunction chi) rho : ℂ) *
          dirichletExplicitFormulaKernel x rho)
  simpa [add_comm] using hsplit.symm

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric

noncomputable def siegelWalfiszHeight (x : ℕ) : ℝ :=
  Real.exp (Real.sqrt (Real.log (x : ℝ)))

theorem eventually_siegelWalfiszHeight_conditions
    (D : ℝ) (_hD : 0 < D) (M : ℕ) (hM : 2 ≤ M) :
    ∀ᶠ x : ℕ in Filter.atTop,
      4 ≤ x ∧
        1 ≤ Real.log (x : ℝ) ∧
          2 ≤ siegelWalfiszHeight x ∧
            siegelWalfiszHeight x ≤ (x : ℝ) ∧
              Real.log (x : ℝ) ^ D ≤ siegelWalfiszHeight x ∧
                4 * Real.sqrt (Real.log (x : ℝ)) ^ 4 ≤
                    Real.exp (Real.sqrt (Real.log (x : ℝ)) / 2) ∧
                  16 * Real.sqrt (Real.log (x : ℝ)) ^ 2 ≤
                    Real.exp (Real.sqrt (Real.log (x : ℝ)) /
                      (8 * (M : ℝ) ^ 2)) := by
  have hxTop : Tendsto (fun x : ℕ ↦ (x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hLTop : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hxTop
  have huTop : Tendsto
      (fun x : ℕ ↦ Real.sqrt (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hLTop
  have hheightTwo : ∀ᶠ x : ℕ in atTop, 2 ≤ siegelWalfiszHeight x :=
    (Real.tendsto_exp_atTop.comp huTop).eventually
      (eventually_ge_atTop 2)
  have hmodulus : ∀ᶠ x : ℕ in atTop,
      Real.log (x : ℝ) ^ D ≤ siegelWalfiszHeight x := by
    have hdom := ((isLittleO_rpow_exp_atTop (2 * D)).comp_tendsto huTop).eventuallyLE
    filter_upwards [hdom,
      hLTop.eventually (eventually_ge_atTop (0 : ℝ))] with x hdomx hLx
    let L : ℝ := Real.log (x : ℝ)
    let u : ℝ := Real.sqrt L
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have husq : u ^ 2 = L := by
      dsimp [u]
      exact Real.sq_sqrt (by simpa [L] using hLx)
    have hpow : L ^ D = u ^ (2 * D) := by
      calc
        L ^ D = (u ^ 2) ^ D := by rw [husq]
        _ = (u ^ (2 : ℝ)) ^ D := by rw [Real.rpow_two]
        _ = u ^ (2 * D) := (Real.rpow_mul hu0 2 D).symm
    simp only [Function.comp_apply, Real.norm_eq_abs] at hdomx
    rw [abs_of_nonneg (Real.rpow_nonneg hu0 (2 * D)),
      abs_of_pos (Real.exp_pos u)] at hdomx
    simpa [L, u, siegelWalfiszHeight, hpow] using hdomx
  have hfour : ∀ᶠ x : ℕ in atTop,
      4 * Real.sqrt (Real.log (x : ℝ)) ^ 4 ≤
        Real.exp (Real.sqrt (Real.log (x : ℝ)) / 2) := by
    have hdom := (((isLittleO_pow_exp_pos_mul_atTop 4
      (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_left 4).comp_tendsto
        huTop).eventuallyLE
    filter_upwards [hdom] with x hdomx
    let u : ℝ := Real.sqrt (Real.log (x : ℝ))
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have hleft : 0 ≤ 4 * u ^ 4 := by positivity
    simp only [Function.comp_apply, Real.norm_eq_abs] at hdomx
    rw [abs_of_nonneg hleft,
      abs_of_pos (Real.exp_pos ((1 / 2 : ℝ) * u))] at hdomx
    simpa [u, div_eq_mul_inv, mul_comm] using hdomx
  have hb : 0 < (1 / (8 * (M : ℝ) ^ 2) : ℝ) := by
    have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.zero_lt_of_lt hM
    positivity
  have hsixteen : ∀ᶠ x : ℕ in atTop,
      16 * Real.sqrt (Real.log (x : ℝ)) ^ 2 ≤
        Real.exp (Real.sqrt (Real.log (x : ℝ)) /
          (8 * (M : ℝ) ^ 2)) := by
    have hlittle := (isLittleO_pow_exp_pos_mul_atTop 2 hb).const_mul_left 16
    have hdom := (hlittle.comp_tendsto huTop).eventuallyLE
    filter_upwards [hdom] with x hdomx
    let u : ℝ := Real.sqrt (Real.log (x : ℝ))
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have hleft : 0 ≤ 16 * u ^ 2 := by positivity
    simp only [Function.comp_apply, Real.norm_eq_abs] at hdomx
    rw [abs_of_nonneg hleft,
      abs_of_pos (Real.exp_pos ((1 / (8 * (M : ℝ) ^ 2)) * u))] at hdomx
    simpa [u, div_eq_mul_inv, mul_comm] using hdomx
  filter_upwards [eventually_ge_atTop 4,
    hLTop.eventually (eventually_ge_atTop (1 : ℝ)), hheightTwo,
    hmodulus, hfour, hsixteen] with x hx hL hheight hmodulus hfour hsixteen
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have huL : Real.sqrt (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) := by
    have hsquare := Real.sq_sqrt (zero_le_one.trans hL)
    have hu := Real.one_le_sqrt.mpr hL
    nlinarith
  have hheightX : siegelWalfiszHeight x ≤ (x : ℝ) := by
    calc
      siegelWalfiszHeight x ≤ Real.exp (Real.log (x : ℝ)) :=
        Real.exp_monotone huL
      _ = (x : ℝ) := Real.exp_log hxpos
  exact ⟨hx, hL, hheight, hheightX, hmodulus, hfour, hsixteen⟩

theorem log_modulus_mul_siegelWalfiszHeight_add_two_bounds
    {x q : ℕ} [NeZero q]
    (hxlog : 1 ≤ Real.log (x : ℝ))
    (hq : (q : ℝ) ≤ siegelWalfiszHeight x) :
    0 < Real.log ((q : ℝ) * (siegelWalfiszHeight x + 2)) ∧
      Real.log ((q : ℝ) * (siegelWalfiszHeight x + 2)) ≤
        4 * Real.sqrt (Real.log (x : ℝ)) := by
  let u : ℝ := Real.sqrt (Real.log (x : ℝ))
  let T : ℝ := Real.exp u
  have hu : 1 ≤ u := by
    dsimp [u]
    exact Real.one_le_sqrt.mpr hxlog
  have hTtwo : 2 < T := by
    dsimp [T]
    exact Real.exp_one_gt_two.trans_le (Real.exp_monotone hu)
  have hqone : (1 : ℝ) ≤ q := by
    exact_mod_cast NeZero.pos q
  have hprodOne : 1 < (q : ℝ) * (T + 2) := by
    have hTadd : 1 < T + 2 := by linarith
    nlinarith [mul_le_mul hqone hTadd.le (by norm_num : (0 : ℝ) ≤ 1)
      (by positivity : (0 : ℝ) ≤ (q : ℝ))]
  have hTadd : T + 2 ≤ 3 * T := by linarith
  have hTsqThree : 3 ≤ T ^ 2 := by nlinarith [sq_nonneg (T - 2)]
  have hprodPow : (q : ℝ) * (T + 2) ≤ T ^ 4 := by
    calc
      (q : ℝ) * (T + 2) ≤ T * (T + 2) :=
        mul_le_mul_of_nonneg_right hq (by positivity)
      _ ≤ T * (3 * T) := mul_le_mul_of_nonneg_left hTadd (by positivity)
      _ = 3 * T ^ 2 := by ring
      _ ≤ T ^ 2 * T ^ 2 :=
        mul_le_mul_of_nonneg_right hTsqThree (sq_nonneg T)
      _ = T ^ 4 := by ring
  have hlogT : Real.log T = u := by simp [T]
  constructor
  · exact Real.log_pos hprodOne
  · have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (q : ℝ) * (T + 2))
      hprodPow
    rw [Real.log_pow, hlogT] at hlog
    simpa [u, T, siegelWalfiszHeight] using hlog

theorem mul_dirichletExplicitFormulaErrorScale_siegelWalfiszHeight_le
    (K : ℝ) (hK : 0 ≤ K) {x q : ℕ} [NeZero q]
    (hxlog : 1 ≤ Real.log (x : ℝ))
    (hq : (q : ℝ) ≤ siegelWalfiszHeight x)
    (habsorb : 4 * Real.sqrt (Real.log (x : ℝ)) ^ 4 ≤
      Real.exp (Real.sqrt (Real.log (x : ℝ)) / 2)) :
    K * dirichletExplicitFormulaErrorScale
        (x : ℝ) q (siegelWalfiszHeight x) ≤
      K * ((x : ℝ) * Real.exp
        (-(1 / 2 : ℝ) * Real.sqrt (Real.log (x : ℝ)))) := by
  let L : ℝ := Real.log (x : ℝ)
  let u : ℝ := Real.sqrt L
  let T : ℝ := Real.exp u
  have hL : 1 ≤ L := by simpa [L] using hxlog
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hu : 1 ≤ u := by
    dsimp [u]
    exact Real.one_le_sqrt.mpr hL
  have huL : u ≤ L := by
    have husq : u ^ 2 = L := by
      dsimp [u]
      exact Real.sq_sqrt (zero_le_one.trans hL)
    nlinarith
  have hxone : (1 : ℝ) < x :=
    (Real.log_pos_iff (Nat.cast_nonneg x)).mp
      (zero_lt_one.trans_le hxlog)
  have hxpos : (0 : ℝ) < x := zero_lt_one.trans hxone
  have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hqT : (q : ℝ) ≤ T := by
    simpa [T, u, L, siegelWalfiszHeight] using hq
  have hlogqNonneg : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqone
  have hlogq : Real.log (q : ℝ) ≤ u := by
    calc
      Real.log (q : ℝ) ≤ Real.log T := Real.log_le_log hqpos hqT
      _ = u := by simp [T]
  have hlogProductNonneg : 0 ≤ Real.log ((x : ℝ) * q) := by
    rw [Real.log_mul hxpos.ne' hqpos.ne']
    exact add_nonneg (zero_le_one.trans hL) hlogqNonneg
  have hlogProduct : Real.log ((x : ℝ) * q) ≤ 2 * L := by
    rw [Real.log_mul hxpos.ne' hqpos.ne']
    linarith
  have hlogSquare : Real.log ((x : ℝ) * q) ^ 2 ≤ 4 * u ^ 4 := by
    have hsquare := pow_le_pow_left₀ hlogProductNonneg hlogProduct 2
    have husq : u ^ 2 = L := by
      dsimp [u]
      exact Real.sq_sqrt (zero_le_one.trans hL)
    calc
      Real.log ((x : ℝ) * q) ^ 2 ≤ (2 * L) ^ 2 := hsquare
      _ = 4 * u ^ 4 := by rw [← husq]; ring
  have habsorb' : 4 * u ^ 4 ≤ Real.exp (u / 2) := by
    simpa [u, L] using habsorb
  have hTpos : 0 < T := by positivity
  rw [dirichletExplicitFormulaErrorScale]
  calc
    K * ((x : ℝ) * Real.log ((x : ℝ) * q) ^ 2 / T) ≤
        K * ((x : ℝ) * (4 * u ^ 4) / T) := by
      gcongr
    _ ≤ K * ((x : ℝ) * Real.exp (u / 2) / T) := by
      gcongr
    _ = K * ((x : ℝ) * Real.exp (-(1 / 2 : ℝ) * u)) := by
      change K * ((x : ℝ) * Real.exp (u / 2) / Real.exp u) = _
      rw [div_eq_mul_inv, ← Real.exp_neg]
      calc
        K * ((x : ℝ) * Real.exp (u / 2) * Real.exp (-u)) =
            K * ((x : ℝ) * (Real.exp (u / 2) * Real.exp (-u))) := by ring
        _ = K * ((x : ℝ) * Real.exp (u / 2 + -u)) := by
          rw [← Real.exp_add]
        _ = K * ((x : ℝ) * Real.exp (-(1 / 2 : ℝ) * u)) := by
          congr 3
          ring
    _ = K * ((x : ℝ) * Real.exp
        (-(1 / 2 : ℝ) * Real.sqrt (Real.log (x : ℝ)))) := by
      rfl

theorem dirichletNonexceptionalSiegelWalfiszEnvelope_le
    (A M : ℕ) (hM : 2 ≤ M) {x q : ℕ} [NeZero q]
    (hxlog : 1 ≤ Real.log (x : ℝ))
    (hq : (q : ℝ) ≤ siegelWalfiszHeight x)
    (habsorb : 16 * Real.sqrt (Real.log (x : ℝ)) ^ 2 ≤
      Real.exp (Real.sqrt (Real.log (x : ℝ)) /
        (8 * (M : ℝ) ^ 2))) :
    96 * (A : ℝ) *
        (x : ℝ) ^ (1 - 1 / ((M : ℝ) ^ 2 *
          Real.log ((q : ℝ) * (siegelWalfiszHeight x + 2)))) *
            Real.log ((q : ℝ) * (siegelWalfiszHeight x + 2)) ^ 2 ≤
      96 * (A : ℝ) * ((x : ℝ) * Real.exp
        (-(1 / (8 * (M : ℝ) ^ 2)) *
          Real.sqrt (Real.log (x : ℝ)))) := by
  let L : ℝ := Real.log (x : ℝ)
  let u : ℝ := Real.sqrt L
  let T : ℝ := Real.exp u
  let m : ℝ := (M : ℝ) ^ 2
  let V : ℝ := Real.log ((q : ℝ) * (T + 2))
  have hL : 1 ≤ L := by simpa [L] using hxlog
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hu : 1 ≤ u := by
    dsimp [u]
    exact Real.one_le_sqrt.mpr hL
  have hupos : 0 < u := zero_lt_one.trans_le hu
  have husq : u ^ 2 = L := by
    dsimp [u]
    exact Real.sq_sqrt (zero_le_one.trans hL)
  have hmpos : 0 < m := by
    dsimp [m]
    positivity
  have hxone : (1 : ℝ) < x :=
    (Real.log_pos_iff (Nat.cast_nonneg x)).mp
      (zero_lt_one.trans_le hxlog)
  have hxpos : (0 : ℝ) < x := zero_lt_one.trans hxone
  have hVbounds : 0 < V ∧ V ≤ 4 * u := by
    simpa [V, T, u, L, siegelWalfiszHeight] using
      (log_modulus_mul_siegelWalfiszHeight_add_two_bounds hxlog hq)
  have hden : 0 < m * V := mul_pos hmpos hVbounds.1
  have hdenUpper : m * V ≤ 4 * m * u := by
    calc
      m * V ≤ m * (4 * u) :=
        mul_le_mul_of_nonneg_left hVbounds.2 hmpos.le
      _ = 4 * m * u := by ring
  have hreciprocal : 1 / (4 * m * u) ≤ 1 / (m * V) :=
    one_div_le_one_div_of_le (by positivity) hdenUpper
  have hscaledReciprocal :
      L * (1 / (4 * m * u)) ≤ L * (1 / (m * V)) :=
    mul_le_mul_of_nonneg_left hreciprocal (zero_le_one.trans hL)
  have hcancel : L * (1 / (4 * m * u)) = u / (4 * m) := by
    rw [← husq]
    field_simp [hmpos.ne', hupos.ne']
  have hlogExponent :
      L * (1 - 1 / (m * V)) ≤ L - u / (4 * m) := by
    calc
      L * (1 - 1 / (m * V)) = L - L * (1 / (m * V)) := by ring
      _ ≤ L - L * (1 / (4 * m * u)) :=
        sub_le_sub_left hscaledReciprocal L
      _ = L - u / (4 * m) := by rw [hcancel]
  have hxpower :
      (x : ℝ) ^ (1 - 1 / (m * V)) ≤
        (x : ℝ) * Real.exp (-(u / (4 * m))) := by
    rw [Real.rpow_def_of_pos hxpos]
    calc
      Real.exp (Real.log (x : ℝ) * (1 - 1 / (m * V))) ≤
          Real.exp (L - u / (4 * m)) := by
        apply Real.exp_monotone
        simpa [L] using hlogExponent
      _ = Real.exp L * Real.exp (-(u / (4 * m))) := by
        rw [show L - u / (4 * m) = L + -(u / (4 * m)) by ring,
          Real.exp_add]
      _ = (x : ℝ) * Real.exp (-(u / (4 * m))) := by
        change Real.exp (Real.log (x : ℝ)) * Real.exp (-(u / (4 * m))) = _
        rw [Real.exp_log hxpos]
  have hVsquare : V ^ 2 ≤ 16 * u ^ 2 := by
    have hsquare := pow_le_pow_left₀ hVbounds.1.le hVbounds.2 2
    calc
      V ^ 2 ≤ (4 * u) ^ 2 := hsquare
      _ = 16 * u ^ 2 := by ring
  have habsorb' : 16 * u ^ 2 ≤ Real.exp (u / (8 * m)) := by
    simpa [u, L, m] using habsorb
  change 96 * (A : ℝ) *
      (x : ℝ) ^ (1 - 1 / (m * V)) * V ^ 2 ≤ _
  calc
    96 * (A : ℝ) * (x : ℝ) ^ (1 - 1 / (m * V)) * V ^ 2 ≤
        96 * (A : ℝ) *
          ((x : ℝ) * Real.exp (-(u / (4 * m)))) * V ^ 2 := by
      gcongr
    _ ≤ 96 * (A : ℝ) *
          ((x : ℝ) * Real.exp (-(u / (4 * m)))) * (16 * u ^ 2) := by
      gcongr
    _ ≤ 96 * (A : ℝ) *
          ((x : ℝ) * Real.exp (-(u / (4 * m)))) *
            Real.exp (u / (8 * m)) := by
      gcongr
    _ = 96 * (A : ℝ) * ((x : ℝ) *
        Real.exp (-(1 / (8 * m)) * u)) := by
      calc
        96 * (A : ℝ) * ((x : ℝ) * Real.exp (-(u / (4 * m)))) *
            Real.exp (u / (8 * m)) =
          96 * (A : ℝ) * ((x : ℝ) *
            (Real.exp (-(u / (4 * m))) * Real.exp (u / (8 * m)))) := by ring
        _ = 96 * (A : ℝ) * ((x : ℝ) *
            Real.exp (-(u / (4 * m)) + u / (8 * m))) := by
          rw [← Real.exp_add]
        _ = 96 * (A : ℝ) * ((x : ℝ) *
            Real.exp (-(1 / (8 * m)) * u)) := by
          congr 3
          ring
    _ = 96 * (A : ℝ) * ((x : ℝ) * Real.exp
        (-(1 / (8 * (M : ℝ) ^ 2)) *
          Real.sqrt (Real.log (x : ℝ)))) := by
      rfl

end PrimeGap186
