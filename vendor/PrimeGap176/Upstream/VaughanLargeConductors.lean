/-
Adapted from OpenAI, PrimeGaps186 (Apache-2.0), commit 61340d0.
See LICENSE-Apache-2.0.txt and NOTICE-PrimeGaps186.md.
Ported selected declarations to Mathlib v4.32.1.
-/
import PrimeGap176.Upstream.VaughanBilinearTerms

/-! The large-conductor primitive-character bound for the full five-term Vaughan mean value. -/

noncomputable section

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff
open scoped ArithmeticFunction.vonMangoldt

noncomputable def vaughanFiveTermEndpointMajorant
    (U V : ℝ) (x q : ℕ) (chi : DirichletCharacter ℂ q) : ℝ :=
  vaughanTwistedSumOneEndpointMaximum U x q chi +
    vaughanTwistedSumTwoEndpointMaximum V x q chi +
    vaughanTwistedSumThreeSmallEndpointMaximum U V x q chi +
    vaughanTwistedSumThreeLargeEndpointMaximum U V x q chi +
    vaughanTwistedSumFourEndpointMaximum U V x q chi

theorem primitiveRawEndpointMaximum_le_vaughanFiveTermEndpointMajorant
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    {x q : ℕ} (hx : 2 ≤ x) (chi : primitiveCharacters q) :
    primitiveRawEndpointMaximum x q chi ≤
      vaughanFiveTermEndpointMajorant U V x q chi.1 := by
  classical
  have hxOne : 1 ≤ x := by omega
  unfold primitiveRawEndpointMaximum
  rw [dif_pos hx]
  apply Finset.sup'_le
  intro y hy
  have hyBounds := Finset.mem_Icc.mp hy
  have hyComponent : y ∈ Finset.Icc 1 x :=
    Finset.mem_Icc.mpr ⟨by omega, hyBounds.2⟩
  have hOne :
      ‖vaughanTwistedSumOne U y q chi.1‖ ≤
        vaughanTwistedSumOneEndpointMaximum U x q chi.1 := by
    unfold vaughanTwistedSumOneEndpointMaximum
    rw [dif_pos hxOne]
    exact Finset.le_sup'
      (fun z ↦ ‖vaughanTwistedSumOne U z q chi.1‖) hyComponent
  have hTwo :
      ‖vaughanTwistedSumTwo V y q chi.1‖ ≤
        vaughanTwistedSumTwoEndpointMaximum V x q chi.1 := by
    unfold vaughanTwistedSumTwoEndpointMaximum
    rw [dif_pos hxOne]
    exact Finset.le_sup'
      (fun z ↦ ‖vaughanTwistedSumTwo V z q chi.1‖) hyComponent
  have hThreeSmall :
      ‖vaughanTwistedSumThreeSmall U V y q chi.1‖ ≤
        vaughanTwistedSumThreeSmallEndpointMaximum U V x q chi.1 := by
    unfold vaughanTwistedSumThreeSmallEndpointMaximum
    rw [dif_pos hxOne]
    exact Finset.le_sup'
      (fun z ↦ ‖vaughanTwistedSumThreeSmall U V z q chi.1‖) hyComponent
  have hThreeLarge :
      ‖vaughanTwistedSumThreeLarge U V y q chi.1‖ ≤
        vaughanTwistedSumThreeLargeEndpointMaximum U V x q chi.1 := by
    unfold vaughanTwistedSumThreeLargeEndpointMaximum
    rw [dif_pos hxOne]
    exact Finset.le_sup'
      (fun z ↦ ‖vaughanTwistedSumThreeLarge U V z q chi.1‖) hyComponent
  have hFour :
      ‖vaughanTwistedSumFour U V y q chi.1‖ ≤
        vaughanTwistedSumFourEndpointMaximum U V x q chi.1 := by
    unfold vaughanTwistedSumFourEndpointMaximum
    rw [dif_pos hxOne]
    exact Finset.le_sup'
      (fun z ↦ ‖vaughanTwistedSumFour U V z q chi.1‖) hyComponent
  rw [twistedChebyshevSum_eq_vaughanFiveTerms hU hV]
  unfold vaughanFiveTermEndpointMajorant
  calc
    ‖vaughanTwistedSumOne U y q chi.1 +
        vaughanTwistedSumTwo V y q chi.1 -
        vaughanTwistedSumThreeSmall U V y q chi.1 -
        vaughanTwistedSumThreeLarge U V y q chi.1 +
        vaughanTwistedSumFour U V y q chi.1‖ ≤
      ‖vaughanTwistedSumOne U y q chi.1 +
          vaughanTwistedSumTwo V y q chi.1 -
          vaughanTwistedSumThreeSmall U V y q chi.1 -
          vaughanTwistedSumThreeLarge U V y q chi.1‖ +
        ‖vaughanTwistedSumFour U V y q chi.1‖ :=
      norm_add_le _ _
    _ ≤
      (‖vaughanTwistedSumOne U y q chi.1 +
          vaughanTwistedSumTwo V y q chi.1 -
          vaughanTwistedSumThreeSmall U V y q chi.1‖ +
        ‖vaughanTwistedSumThreeLarge U V y q chi.1‖) +
        ‖vaughanTwistedSumFour U V y q chi.1‖ := by
      gcongr
      exact norm_sub_le _ _
    _ ≤
      ((‖vaughanTwistedSumOne U y q chi.1 +
          vaughanTwistedSumTwo V y q chi.1‖ +
        ‖vaughanTwistedSumThreeSmall U V y q chi.1‖) +
        ‖vaughanTwistedSumThreeLarge U V y q chi.1‖) +
        ‖vaughanTwistedSumFour U V y q chi.1‖ := by
      gcongr
      exact norm_sub_le _ _
    _ ≤
      (((‖vaughanTwistedSumOne U y q chi.1‖ +
          ‖vaughanTwistedSumTwo V y q chi.1‖) +
        ‖vaughanTwistedSumThreeSmall U V y q chi.1‖) +
        ‖vaughanTwistedSumThreeLarge U V y q chi.1‖) +
        ‖vaughanTwistedSumFour U V y q chi.1‖ := by
      gcongr
      exact norm_add_le _ _
    _ ≤ _ := by
      gcongr

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff

theorem sum_weightedPrimitiveVaughanFiveTermEndpointMajorant_eq
    (U V : ℝ) (x Q : ℕ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanFiveTermEndpointMajorant U V x q chi.1) =
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanTwistedSumOneEndpointMaximum U x q chi.1) +
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanTwistedSumTwoEndpointMaximum V x q chi.1) +
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanTwistedSumThreeSmallEndpointMaximum U V x q chi.1) +
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanTwistedSumThreeLargeEndpointMaximum U V x q chi.1) +
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanTwistedSumFourEndpointMaximum U V x q chi.1) := by
  simp_rw [vaughanFiveTermEndpointMajorant, Finset.sum_add_distrib, mul_add]
  repeat rw [Finset.sum_add_distrib]

theorem primitiveRawMeanValueCumulative_nat_le_vaughanFiveTermAggregate
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    {x Q : ℕ} (hx : 2 ≤ x) :
    primitiveRawMeanValueCumulative x Q ≤
      ∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanFiveTermEndpointMajorant U V x q chi.1 := by
  rw [primitiveRawMeanValueCumulative_nat_eq_weightedRawEndpointMaximum]
  apply Finset.sum_le_sum
  intro q _hq
  apply mul_le_mul_of_nonneg_left
  · apply Finset.sum_le_sum
    intro chi _hchi
    exact primitiveRawEndpointMaximum_le_vaughanFiveTermEndpointMajorant
      hU hV hx chi
  · positivity

theorem primitiveRawMeanValueCumulative_nat_le_vaughanPrimitiveMeanMajorant_of_psi
    {A U V : ℝ}
    (hA : 0 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    {x Q : ℕ} (hx : 4 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hQ : 2 ≤ Q) (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    primitiveRawMeanValueCumulative x Q ≤
      vaughanPrimitiveMeanMajorant A U V x Q := by
  have hpsiU : Chebyshev.psi U ≤ A * U :=
    hpsi U (zero_le_one.trans hU)
  have hOne :=
    sum_weightedPrimitiveVaughanTwistedSumOneEndpointMaximum_le
      hpsiU x Q
  have hTwo :=
    (sum_weightedPrimitiveVaughanTwistedSumTwoEndpointMaximum_lt
      (V := V) (x := x) (Q := Q) hx hV hQ hQsqrt).le
  have hThreeSmall :=
    (sum_weightedPrimitiveVaughanTwistedSumThreeSmallEndpointMaximum_lt
      (U := U) (V := V) (x := x) (Q := Q) hx hU hQ hQsqrt).le
  have hThreeLarge :=
    sum_weightedPrimitiveVaughanTwistedSumThreeLargeEndpointMaximum_le
      (U := U) (V := V) (x := x) (Q := Q) (by omega) hU hV
  have hFour :=
    sum_weightedPrimitiveVaughanTwistedSumFourEndpointMaximum_le_of_psi
      (A := A) (U := U) (V := V) (x := x) (Q := Q)
      hA hpsi (by omega) hU hV
  calc
    primitiveRawMeanValueCumulative x Q ≤
        ∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : primitiveCharacters q,
              vaughanFiveTermEndpointMajorant U V x q chi.1 :=
      primitiveRawMeanValueCumulative_nat_le_vaughanFiveTermAggregate
        hU hV (by omega)
    _ =
        (∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : primitiveCharacters q,
              vaughanTwistedSumOneEndpointMaximum U x q chi.1) +
        (∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : primitiveCharacters q,
              vaughanTwistedSumTwoEndpointMaximum V x q chi.1) +
        (∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : primitiveCharacters q,
              vaughanTwistedSumThreeSmallEndpointMaximum U V x q chi.1) +
        (∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : primitiveCharacters q,
              vaughanTwistedSumThreeLargeEndpointMaximum U V x q chi.1) +
        (∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : primitiveCharacters q,
              vaughanTwistedSumFourEndpointMaximum U V x q chi.1) :=
      sum_weightedPrimitiveVaughanFiveTermEndpointMajorant_eq U V x Q
    _ ≤ vaughanPrimitiveMeanMajorant A U V x Q := by
      unfold vaughanPrimitiveMeanMajorant
      linarith

theorem self_le_vaughanPrimitiveMeanCoefficient (A : ℝ) :
    A ≤ vaughanPrimitiveMeanCoefficient A :=
  le_max_left _ _

theorem akbaryHambrookBilinearConstant_div_log_two_le_vaughanPrimitiveMeanCoefficient
    (A : ℝ) :
    akbaryHambrookBilinearConstant / Real.log 2 ≤
      vaughanPrimitiveMeanCoefficient A :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem vaughanFourthBlockConstant_div_log_two_le_vaughanPrimitiveMeanCoefficient
    (A : ℝ) :
    vaughanFourthBlockConstant A / Real.log 2 ≤
      vaughanPrimitiveMeanCoefficient A :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem one_le_vaughanPrimitiveMeanCoefficient
    {A : ℝ} (hA : 1 ≤ A) :
    1 ≤ vaughanPrimitiveMeanCoefficient A :=
  hA.trans (self_le_vaughanPrimitiveMeanCoefficient A)

theorem vaughanPrimitiveMeanMajorant_le_coefficient_mul_scales
    {A U V : ℝ} {x Q : ℕ}
    (hA : 1 ≤ A) (hx : 4 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    vaughanPrimitiveMeanMajorant A U V x Q ≤
      vaughanPrimitiveMeanCoefficient A *
        vaughanPrimitiveMeanAlgebraicScale U V x (Q : ℝ) *
          vaughanPrimitiveMeanLogScale U V x := by
  let q : ℝ := Q
  let B1 : ℝ := U * q ^ 2
  let B2 : ℝ := (x : ℝ) + q ^ 2 * Real.sqrt q * V
  let B3 : ℝ := (x : ℝ) + q ^ 2 * Real.sqrt q * U
  let B4 : ℝ :=
    (x : ℝ) + q * Real.sqrt ((x : ℝ) * U * V) +
      Real.sqrt 2 * q * (x : ℝ) / Real.sqrt U +
      q ^ 2 * Real.sqrt (x : ℝ)
  let B5 : ℝ :=
    (x : ℝ) + q * (x : ℝ) / Real.sqrt V +
      Real.sqrt 2 * q * (x : ℝ) / Real.sqrt U +
      q ^ 2 * Real.sqrt (x : ℝ)
  let L1 : ℝ := Real.log ((x : ℝ) * V) ^ 2
  let L2 : ℝ := Real.log ((x : ℝ) * U) ^ 2
  let L3 : ℝ := Real.log (2 * U * V) ^ 2 * Real.log (4 * (x : ℝ))
  let L4 : ℝ :=
    vaughanFourthScaleLog V x * Real.sqrt (vaughanFourthScaleLog V x) *
      Real.log (Real.exp 3 * V) * Real.log (4 * (x : ℝ))
  let C : ℝ := vaughanPrimitiveMeanCoefficient A
  let L : ℝ := vaughanPrimitiveMeanLogScale U V x
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hV0 : 0 ≤ V := zero_le_one.trans hV
  have hC0 : 0 ≤ C := vaughanPrimitiveMeanCoefficient_nonneg A
  have hCone : 1 ≤ C := one_le_vaughanPrimitiveMeanCoefficient hA
  have hL0 : 0 ≤ L := vaughanPrimitiveMeanLogScale_nonneg U V x
  have hLone : 1 ≤ L := one_le_vaughanPrimitiveMeanLogScale hx hV
  have hlogFourX : 0 ≤ Real.log (4 * (x : ℝ)) := by
    apply Real.log_nonneg
    have hxReal : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    nlinarith
  have hlogExpV : 0 ≤ Real.log (Real.exp 3 * V) := by
    apply Real.log_nonneg
    have hexp : 1 ≤ Real.exp (3 : ℝ) := (Real.one_le_exp_iff).2 (by norm_num)
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Real.exp 3 * V :=
        mul_le_mul hexp hV (by norm_num) (Real.exp_pos 3).le
  have hB1 : 0 ≤ B1 := by dsimp only [B1]; positivity
  have hB2 : 0 ≤ B2 := by dsimp only [B2]; positivity
  have hB3 : 0 ≤ B3 := by dsimp only [B3]; positivity
  have hB4 : 0 ≤ B4 := by dsimp only [B4]; positivity
  have hB5 : 0 ≤ B5 := by dsimp only [B5]; positivity
  have hL1 : 0 ≤ L1 := by dsimp only [L1]; positivity
  have hL2 : 0 ≤ L2 := by dsimp only [L2]; positivity
  have hL3 : 0 ≤ L3 := by dsimp only [L3]; positivity
  have hL4 : 0 ≤ L4 := by
    dsimp only [L4]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (vaughanFourthScaleLog_nonneg V x)
          (Real.sqrt_nonneg _)) hlogExpV) hlogFourX
  have hL1L : L1 ≤ L :=
    vaughanPrimitiveMeanLogScale_first_le U V x
  have hL2L : L2 ≤ L :=
    vaughanPrimitiveMeanLogScale_second_le U V x
  have hL3L : L3 ≤ L :=
    vaughanPrimitiveMeanLogScale_third_le U V x
  have hL4L : L4 ≤ L :=
    vaughanPrimitiveMeanLogScale_fourth_le U V x
  have hterm1 : A * B1 ≤ C * B1 * L := by
    calc
      A * B1 ≤ C * B1 :=
        mul_le_mul_of_nonneg_right
          (self_le_vaughanPrimitiveMeanCoefficient A) hB1
      _ = C * B1 * 1 := by ring
      _ ≤ C * B1 * L :=
        mul_le_mul_of_nonneg_left hLone (mul_nonneg hC0 hB1)
  have hterm2 : B2 * L1 ≤ C * B2 * L := by
    calc
      B2 * L1 ≤ B2 * L := mul_le_mul_of_nonneg_left hL1L hB2
      _ = 1 * (B2 * L) := by ring
      _ ≤ C * (B2 * L) :=
        mul_le_mul_of_nonneg_right hCone (mul_nonneg hB2 hL0)
      _ = C * B2 * L := by ring
  have hterm3 : B3 * L2 ≤ C * B3 * L := by
    calc
      B3 * L2 ≤ B3 * L := mul_le_mul_of_nonneg_left hL2L hB3
      _ = 1 * (B3 * L) := by ring
      _ ≤ C * (B3 * L) :=
        mul_le_mul_of_nonneg_right hCone (mul_nonneg hB3 hL0)
      _ = C * B3 * L := by ring
  have hterm4 :
      akbaryHambrookBilinearConstant / Real.log 2 * B4 * L3 ≤ C * B4 * L := by
    calc
      akbaryHambrookBilinearConstant / Real.log 2 * B4 * L3 =
          (akbaryHambrookBilinearConstant / Real.log 2) * (B4 * L3) := by ring
      _ ≤ C * (B4 * L3) := mul_le_mul_of_nonneg_right
        (akbaryHambrookBilinearConstant_div_log_two_le_vaughanPrimitiveMeanCoefficient A)
        (mul_nonneg hB4 hL3)
      _ = C * B4 * L3 := by ring
      _ ≤ C * B4 * L :=
        mul_le_mul_of_nonneg_left hL3L (mul_nonneg hC0 hB4)
  have hterm5 :
      vaughanFourthBlockConstant A / Real.log 2 * B5 * L4 ≤
        C * B5 * L := by
    calc
      vaughanFourthBlockConstant A / Real.log 2 * B5 * L4 =
          (vaughanFourthBlockConstant A / Real.log 2) * (B5 * L4) := by ring
      _ ≤ C * (B5 * L4) := mul_le_mul_of_nonneg_right
        (vaughanFourthBlockConstant_div_log_two_le_vaughanPrimitiveMeanCoefficient A)
        (mul_nonneg hB5 hL4)
      _ = C * B5 * L4 := by ring
      _ ≤ C * B5 * L :=
        mul_le_mul_of_nonneg_left hL4L (mul_nonneg hC0 hB5)
  have hmajorant :
      vaughanPrimitiveMeanMajorant A U V x Q =
        A * B1 + B2 * L1 + B3 * L2 +
          akbaryHambrookBilinearConstant / Real.log 2 * B4 * L3 +
          vaughanFourthBlockConstant A / Real.log 2 * B5 * L4 := by
    unfold vaughanPrimitiveMeanMajorant
    dsimp only [q, B1, B2, B3, B4, B5, L1, L2, L3, L4]
    ring
  have hscale :
      vaughanPrimitiveMeanAlgebraicScale U V x (Q : ℝ) =
        B1 + B2 + B3 + B4 + B5 := by
    unfold vaughanPrimitiveMeanAlgebraicScale
    dsimp only [q, B1, B2, B3, B4, B5]
  rw [hmajorant, hscale]
  change _ ≤ C * (B1 + B2 + B3 + B4 + B5) * L
  calc
    _ ≤ C * B1 * L + C * B2 * L + C * B3 * L +
        C * B4 * L + C * B5 * L := by linarith
    _ = C * (B1 + B2 + B3 + B4 + B5) * L := by ring

theorem vaughanPrimitiveMeanMajorant_low_le_polynomial_mul_logPower
    {A : ℝ} (hA : 1 ≤ A) {x Q : ℕ} (hx : 4 ≤ x)
    (hQ : (Q : ℝ) ≤ vaughanCubeRoot x) :
    vaughanPrimitiveMeanMajorant
        A (vaughanCubeRoot x) (vaughanCubeRoot x) x Q ≤
      vaughanPrimitiveMeanConstant A *
        vaughanPrimitiveMeanPolynomial x Q *
          vaughanPrimitiveMeanLogPower x := by
  have hx1 : 1 ≤ x := by omega
  have hc1 : 1 ≤ vaughanCubeRoot x := one_le_vaughanCubeRoot hx1
  have hcoefficient : 0 ≤ vaughanPrimitiveMeanCoefficient A :=
    vaughanPrimitiveMeanCoefficient_nonneg A
  have hscale : 0 ≤ vaughanPrimitiveMeanLogScale
      (vaughanCubeRoot x) (vaughanCubeRoot x) x :=
    vaughanPrimitiveMeanLogScale_nonneg _ _ _
  have hpolynomial : 0 ≤
      vaughanPrimitiveMeanPolynomial x (Q : ℝ) :=
    vaughanPrimitiveMeanPolynomial_nonneg x (by positivity)
  have hlogPower : 0 ≤ vaughanPrimitiveMeanLogPower x :=
    vaughanPrimitiveMeanLogPower_nonneg x
  have halgebraic :=
    vaughanPrimitiveMeanAlgebraicScale_low_le_polynomial
      hx (by positivity : (0 : ℝ) ≤ Q) hQ
  have hlog := vaughanPrimitiveMeanLogScale_low_le hx
  have hlogCoefficient :=
    vaughanPrimitiveMeanLowLogCoefficient_le_high
  calc
    vaughanPrimitiveMeanMajorant
        A (vaughanCubeRoot x) (vaughanCubeRoot x) x Q ≤
        vaughanPrimitiveMeanCoefficient A *
          vaughanPrimitiveMeanAlgebraicScale
            (vaughanCubeRoot x) (vaughanCubeRoot x) x (Q : ℝ) *
          vaughanPrimitiveMeanLogScale
            (vaughanCubeRoot x) (vaughanCubeRoot x) x :=
      vaughanPrimitiveMeanMajorant_le_coefficient_mul_scales
        hA hx hc1 hc1
    _ ≤ vaughanPrimitiveMeanCoefficient A *
          vaughanPrimitiveMeanPolynomial x Q *
          vaughanPrimitiveMeanLogScale
            (vaughanCubeRoot x) (vaughanCubeRoot x) x := by
      apply mul_le_mul_of_nonneg_right _ hscale
      exact mul_le_mul_of_nonneg_left halgebraic hcoefficient
    _ ≤ vaughanPrimitiveMeanCoefficient A *
          vaughanPrimitiveMeanPolynomial x Q *
          (vaughanPrimitiveMeanLowLogCoefficient *
            vaughanPrimitiveMeanLogPower x) :=
      mul_le_mul_of_nonneg_left hlog
        (mul_nonneg hcoefficient hpolynomial)
    _ ≤ vaughanPrimitiveMeanCoefficient A *
          vaughanPrimitiveMeanPolynomial x Q *
          (vaughanPrimitiveMeanHighLogCoefficient *
            vaughanPrimitiveMeanLogPower x) := by
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg hcoefficient hpolynomial)
      exact mul_le_mul_of_nonneg_right hlogCoefficient hlogPower
    _ = vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanPolynomial x Q *
          vaughanPrimitiveMeanLogPower x := by
      unfold vaughanPrimitiveMeanConstant
      ring

theorem vaughanPrimitiveMeanMajorant_high_le_polynomial_mul_logPower
    {A : ℝ} (hA : 1 ≤ A) {x Q : ℕ} (hx : 4 ≤ x)
    (hQ : vaughanCubeRoot x ≤ (Q : ℝ))
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    vaughanPrimitiveMeanMajorant
        A (vaughanCubeRoot x ^ 2 / (Q : ℝ))
          (vaughanCubeRoot x ^ 2 / (Q : ℝ)) x Q ≤
      vaughanPrimitiveMeanConstant A *
        vaughanPrimitiveMeanPolynomial x Q *
          vaughanPrimitiveMeanLogPower x := by
  let U : ℝ := vaughanCubeRoot x ^ 2 / (Q : ℝ)
  have hU : 1 ≤ U :=
    one_le_vaughanPrimitiveMeanHighCutoff hx hQ hQsqrt
  have hcoefficient : 0 ≤ vaughanPrimitiveMeanCoefficient A :=
    vaughanPrimitiveMeanCoefficient_nonneg A
  have hscale : 0 ≤ vaughanPrimitiveMeanLogScale U U x :=
    vaughanPrimitiveMeanLogScale_nonneg _ _ _
  have hpolynomial : 0 ≤
      vaughanPrimitiveMeanPolynomial x (Q : ℝ) :=
    vaughanPrimitiveMeanPolynomial_nonneg x (by positivity)
  have halgebraic :=
    vaughanPrimitiveMeanAlgebraicScale_high_le_polynomial hx hQ hQsqrt
  have hlog := vaughanPrimitiveMeanLogScale_high_le hx hQ hQsqrt
  calc
    vaughanPrimitiveMeanMajorant A U U x Q ≤
        vaughanPrimitiveMeanCoefficient A *
          vaughanPrimitiveMeanAlgebraicScale U U x (Q : ℝ) *
          vaughanPrimitiveMeanLogScale U U x :=
      vaughanPrimitiveMeanMajorant_le_coefficient_mul_scales
        hA hx hU hU
    _ ≤ vaughanPrimitiveMeanCoefficient A *
          vaughanPrimitiveMeanPolynomial x Q *
          vaughanPrimitiveMeanLogScale U U x := by
      apply mul_le_mul_of_nonneg_right _ hscale
      exact mul_le_mul_of_nonneg_left halgebraic hcoefficient
    _ ≤ vaughanPrimitiveMeanCoefficient A *
          vaughanPrimitiveMeanPolynomial x Q *
          (vaughanPrimitiveMeanHighLogCoefficient *
            vaughanPrimitiveMeanLogPower x) :=
      mul_le_mul_of_nonneg_left hlog
        (mul_nonneg hcoefficient hpolynomial)
    _ = vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanPolynomial x Q *
          vaughanPrimitiveMeanLogPower x := by
      unfold vaughanPrimitiveMeanConstant
      ring

theorem self_le_vaughanPrimitiveMeanConstant
    (A : ℝ) :
    A ≤ vaughanPrimitiveMeanConstant A := by
  unfold vaughanPrimitiveMeanConstant
  calc
    A ≤ vaughanPrimitiveMeanCoefficient A :=
      self_le_vaughanPrimitiveMeanCoefficient A
    _ = vaughanPrimitiveMeanCoefficient A * 1 := by ring
    _ ≤ vaughanPrimitiveMeanCoefficient A *
        vaughanPrimitiveMeanHighLogCoefficient :=
      mul_le_mul_of_nonneg_left
        one_le_vaughanPrimitiveMeanHighLogCoefficient
        (vaughanPrimitiveMeanCoefficient_nonneg A)

theorem primitiveRawMeanValueCumulative_nat_le_vaughan_bound_of_psi
    {A : ℝ} (hA : 1 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    {x Q : ℕ} (hx : 4 ≤ x)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    primitiveRawMeanValueCumulative x Q ≤
      vaughanPrimitiveMeanConstant A *
        vaughanPrimitiveMeanPolynomial x Q *
          vaughanPrimitiveMeanLogPower x := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  by_cases hQlarge : 2 ≤ Q
  · by_cases hQlow : (Q : ℝ) ≤ vaughanCubeRoot x
    · exact
        (primitiveRawMeanValueCumulative_nat_le_vaughanPrimitiveMeanMajorant_of_psi
          hA0 hpsi hx (one_le_vaughanCubeRoot (by omega))
            (one_le_vaughanCubeRoot (by omega)) hQlarge hQsqrt).trans
          (vaughanPrimitiveMeanMajorant_low_le_polynomial_mul_logPower hA hx hQlow)
    · have hQhigh : vaughanCubeRoot x ≤ (Q : ℝ) := le_of_not_ge hQlow
      have hcutoff : 1 ≤ vaughanCubeRoot x ^ 2 / (Q : ℝ) :=
        one_le_vaughanPrimitiveMeanHighCutoff hx hQhigh hQsqrt
      exact
        (primitiveRawMeanValueCumulative_nat_le_vaughanPrimitiveMeanMajorant_of_psi
          hA0 hpsi hx hcutoff hcutoff hQlarge hQsqrt).trans
          (vaughanPrimitiveMeanMajorant_high_le_polynomial_mul_logPower
            hA hx hQhigh hQsqrt)
  · have hQone : Q ≤ 1 := by omega
    have hQoneReal : (Q : ℝ) ≤ 1 := by exact_mod_cast hQone
    have hQsq : (Q : ℝ) ^ 2 ≤ 1 := by
      have hQ0 : (0 : ℝ) ≤ Q := by positivity
      nlinarith
    have hpsiX : Chebyshev.psi x ≤ A * (x : ℝ) :=
      hpsi (x : ℝ) (by positivity)
    have hsmall : primitiveRawMeanValueCumulative x Q ≤ A * (x : ℝ) := by
      calc
        primitiveRawMeanValueCumulative x Q ≤
            Chebyshev.psi x * (Q : ℝ) ^ 2 :=
          primitiveRawMeanValueCumulative_nat_le_psi_mul_sq x Q
        _ ≤ (A * (x : ℝ)) * (Q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hpsiX (sq_nonneg _)
        _ ≤ A * (x : ℝ) := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hQsq
              (mul_nonneg hA0 (by positivity : (0 : ℝ) ≤ x))
    have hconstant : A ≤ vaughanPrimitiveMeanConstant A :=
      self_le_vaughanPrimitiveMeanConstant A
    have hconstant0 : 0 ≤ vaughanPrimitiveMeanConstant A :=
      vaughanPrimitiveMeanConstant_nonneg A
    have hpolynomial : (x : ℝ) ≤
        vaughanPrimitiveMeanPolynomial x (Q : ℝ) :=
      natCast_le_vaughanPrimitiveMeanPolynomial x (by positivity)
    have hpolynomial0 : 0 ≤
        vaughanPrimitiveMeanPolynomial x (Q : ℝ) :=
      vaughanPrimitiveMeanPolynomial_nonneg x (by positivity)
    have hlogPower : 1 ≤ vaughanPrimitiveMeanLogPower x :=
      one_le_vaughanPrimitiveMeanLogPower hx
    apply hsmall.trans
    calc
      A * (x : ℝ) ≤
          vaughanPrimitiveMeanConstant A *
            vaughanPrimitiveMeanPolynomial x Q :=
        mul_le_mul hconstant hpolynomial (by positivity) hconstant0
      _ = vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanPolynomial x Q * 1 := by ring
      _ ≤ vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanPolynomial x Q *
            vaughanPrimitiveMeanLogPower x :=
        mul_le_mul_of_nonneg_left hlogPower
          (mul_nonneg hconstant0 hpolynomial0)

theorem primitiveRawMeanValueCumulative_le_vaughan_bound_of_psi
    {A t : ℝ} (hA : 1 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    {x : ℕ} (hx : 4 ≤ x) (ht0 : 0 ≤ t)
    (htsqrt : t ≤ Real.sqrt (x : ℝ)) :
    primitiveRawMeanValueCumulative x t ≤
      vaughanPrimitiveMeanConstant A *
        vaughanPrimitiveMeanPolynomial x t *
          vaughanPrimitiveMeanLogPower x := by
  have hfloor : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
  have hfloorSqrt : (⌊t⌋₊ : ℝ) ≤ Real.sqrt (x : ℝ) :=
    hfloor.trans htsqrt
  have hnatural :=
    primitiveRawMeanValueCumulative_nat_le_vaughan_bound_of_psi
      hA hpsi hx hfloorSqrt
  have hpolynomial :=
    vaughanPrimitiveMeanPolynomial_mono x
      (Nat.cast_nonneg ⌊t⌋₊) hfloor
  have hconstant0 : 0 ≤ vaughanPrimitiveMeanConstant A :=
    vaughanPrimitiveMeanConstant_nonneg A
  have hlogPower0 : 0 ≤ vaughanPrimitiveMeanLogPower x :=
    vaughanPrimitiveMeanLogPower_nonneg x
  have henlarged :
      primitiveRawMeanValueCumulative x (⌊t⌋₊ : ℝ) ≤
        vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanPolynomial x t *
            vaughanPrimitiveMeanLogPower x := by
    apply hnatural.trans
    apply mul_le_mul_of_nonneg_right _ hlogPower0
    exact mul_le_mul_of_nonneg_left hpolynomial hconstant0
  simpa only [primitiveRawMeanValueCumulative, Nat.floor_natCast] using
    henlarged

theorem primitiveRawMeanValueCumulative_measurable (x : ℕ) :
    Measurable (primitiveRawMeanValueCumulative x) := by
  unfold primitiveRawMeanValueCumulative
  change Measurable
    ((fun n : ℕ ↦ ∑ q ∈ Finset.Icc 0 n,
      primitiveRawMeanValueWeight x q) ∘ (Nat.floor : ℝ → ℕ))
  exact
    (measurable_of_countable
      (fun n : ℕ ↦ ∑ q ∈ Finset.Icc 0 n, primitiveRawMeanValueWeight x q)).comp
        (Nat.measurable_floor (R := ℝ))

theorem primitiveRawMeanValueCumulative_div_sq_le_of_psi
    {A : ℝ} (hA : 1 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    {x : ℕ} (hx : 4 ≤ x) {Q1 Q t : ℝ}
    (hQ1 : 1 ≤ Q1)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ)) (ht : t ∈ Set.Ioc Q1 Q) :
    primitiveRawMeanValueCumulative x t / t ^ 2 ≤
      (vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanLogPower x) *
        (vaughanPrimitiveMeanPolynomial x t / t ^ 2) := by
  have ht0 : 0 ≤ t := (zero_le_one.trans hQ1).trans ht.1.le
  have htsqrt : t ≤ Real.sqrt (x : ℝ) := ht.2.trans hQsqrt
  have hcumulative :=
    primitiveRawMeanValueCumulative_le_vaughan_bound_of_psi
      hA hpsi hx ht0 htsqrt
  calc
    primitiveRawMeanValueCumulative x t / t ^ 2 ≤
        (vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanPolynomial x t *
            vaughanPrimitiveMeanLogPower x) / t ^ 2 :=
      div_le_div_of_nonneg_right hcumulative (sq_nonneg t)
    _ = (vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanLogPower x) *
        (vaughanPrimitiveMeanPolynomial x t / t ^ 2) := by
      ring

theorem integrableOn_scaled_vaughanPrimitiveMeanPolynomial_div_sq
    (A : ℝ) (x : ℕ) {Q1 Q : ℝ} (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    IntegrableOn
      (fun t ↦ (vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanLogPower x) *
        (vaughanPrimitiveMeanPolynomial x t / t ^ 2))
      (Set.Ioc Q1 Q) := by
  have hbase : IntegrableOn
      (fun t ↦ vaughanPrimitiveMeanPolynomial x t / t ^ 2)
      (Set.Ioc Q1 Q) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hQ).mp
      (vaughanPrimitiveMeanPolynomial_div_sq_intervalIntegrable x hQ1 hQ)
  exact hbase.const_mul _

theorem integrableOn_primitiveRawMeanValueCumulative_div_sq_of_psi
    {A : ℝ} (hA : 1 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    {x : ℕ} (hx : 4 ≤ x) {Q1 Q : ℝ}
    (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ)) :
    IntegrableOn
      (fun t ↦ primitiveRawMeanValueCumulative x t / t ^ 2)
      (Set.Ioc Q1 Q) := by
  have hscaled :=
    integrableOn_scaled_vaughanPrimitiveMeanPolynomial_div_sq
      A x hQ1 hQ
  have hmeasurable : Measurable
      (fun t ↦ primitiveRawMeanValueCumulative x t / t ^ 2) :=
    (primitiveRawMeanValueCumulative_measurable x).div
      (measurable_id.pow_const 2)
  apply Integrable.mono_nonneg hscaled
  · exact hmeasurable.aestronglyMeasurable.restrict
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦
      div_nonneg (primitiveRawMeanValueCumulative_nonneg x t) (sq_nonneg t)
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht ↦
      primitiveRawMeanValueCumulative_div_sq_le_of_psi
        hA hpsi hx hQ1 hQsqrt ht

theorem integral_primitiveRawMeanValueCumulative_div_sq_le_of_psi
    {A : ℝ} (hA : 1 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    {x : ℕ} (hx : 4 ≤ x) {Q1 Q : ℝ}
    (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ)) :
    (∫ t in Set.Ioc Q1 Q,
      primitiveRawMeanValueCumulative x t / t ^ 2) ≤
      (vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanLogPower x) *
        ∫ t in Set.Ioc Q1 Q,
          vaughanPrimitiveMeanPolynomial x t / t ^ 2 := by
  have hcumulative :=
    integrableOn_primitiveRawMeanValueCumulative_div_sq_of_psi
      hA hpsi hx hQ1 hQ hQsqrt
  have hscaled :=
    integrableOn_scaled_vaughanPrimitiveMeanPolynomial_div_sq
      A x hQ1 hQ
  calc
    (∫ t in Set.Ioc Q1 Q,
        primitiveRawMeanValueCumulative x t / t ^ 2) ≤
        ∫ t in Set.Ioc Q1 Q,
          (vaughanPrimitiveMeanConstant A *
              vaughanPrimitiveMeanLogPower x) *
            (vaughanPrimitiveMeanPolynomial x t / t ^ 2) := by
      apply integral_mono_ae hcumulative hscaled
      exact ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht ↦
        primitiveRawMeanValueCumulative_div_sq_le_of_psi
          hA hpsi hx hQ1 hQsqrt ht
    _ = (vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanLogPower x) *
        ∫ t in Set.Ioc Q1 Q,
          vaughanPrimitiveMeanPolynomial x t / t ^ 2 := by
      rw [integral_const_mul]

theorem primitiveRawMeanValue_lowerBoundary_nonpos
    (x : ℕ) {Q1 : ℝ} (hQ1 : 0 ≤ Q1) :
    -(Q1⁻¹ * primitiveRawMeanValueCumulative x Q1) ≤ 0 :=
  neg_nonpos.mpr
    (mul_nonneg (inv_nonneg.mpr hQ1)
      (primitiveRawMeanValueCumulative_nonneg x Q1))

theorem primitiveRawMeanValueAbelExpression_natUpper_le_sharp_of_psi
    {A : ℝ} (hA : 1 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    {x Q : ℕ} (hx : 4 ≤ x) {Q1 : ℝ}
    (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ (Q : ℝ))
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (Q : ℝ)⁻¹ * primitiveRawMeanValueCumulative x Q -
        Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 +
        ∫ t in Set.Ioc Q1 (Q : ℝ),
          primitiveRawMeanValueCumulative x t / t ^ 2 ≤
      vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanAbelSharpPolynomial x Q1 (Q : ℝ) *
          vaughanPrimitiveMeanLogPower x -
        Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 := by
  have hQ0 : 0 ≤ (Q : ℝ) := (zero_le_one.trans hQ1).trans hQ
  have hendpointBound :=
    primitiveRawMeanValueCumulative_le_vaughan_bound_of_psi
      hA hpsi hx hQ0 hQsqrt
  have hendpoint :
      (Q : ℝ)⁻¹ * primitiveRawMeanValueCumulative x Q ≤
        (Q : ℝ)⁻¹ *
          (vaughanPrimitiveMeanConstant A *
            vaughanPrimitiveMeanPolynomial x Q *
              vaughanPrimitiveMeanLogPower x) :=
    mul_le_mul_of_nonneg_left hendpointBound (inv_nonneg.mpr hQ0)
  have hintegral :=
    integral_primitiveRawMeanValueCumulative_div_sq_le_of_psi
      hA hpsi hx hQ1 hQ hQsqrt
  calc
    (Q : ℝ)⁻¹ * primitiveRawMeanValueCumulative x Q -
          Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 +
          ∫ t in Set.Ioc Q1 (Q : ℝ),
            primitiveRawMeanValueCumulative x t / t ^ 2 ≤
        (Q : ℝ)⁻¹ *
            (vaughanPrimitiveMeanConstant A *
              vaughanPrimitiveMeanPolynomial x Q *
                vaughanPrimitiveMeanLogPower x) -
          Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 +
          (vaughanPrimitiveMeanConstant A *
              vaughanPrimitiveMeanLogPower x) *
            ∫ t in Set.Ioc Q1 (Q : ℝ),
              vaughanPrimitiveMeanPolynomial x t / t ^ 2 := by
      linarith
    _ = vaughanPrimitiveMeanConstant A *
          ((Q : ℝ)⁻¹ *
              vaughanPrimitiveMeanPolynomial x Q +
            ∫ t in Set.Ioc Q1 (Q : ℝ),
              vaughanPrimitiveMeanPolynomial x t / t ^ 2) *
          vaughanPrimitiveMeanLogPower x -
        Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 := by
      ring
    _ = vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanAbelSharpPolynomial x Q1 (Q : ℝ) *
          vaughanPrimitiveMeanLogPower x -
        Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 := by
      rw [inv_mul_polynomial_add_integral_eq_abelSharp x hQ1 hQ]

theorem primitiveRawMeanValueAbelExpression_natUpper_le_envelope_of_psi
    {A : ℝ} (hA : 1 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    {x Q : ℕ} (hx : 4 ≤ x) {Q1 : ℝ}
    (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ (Q : ℝ))
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (Q : ℝ)⁻¹ * primitiveRawMeanValueCumulative x Q -
        Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 +
        ∫ t in Set.Ioc Q1 (Q : ℝ),
          primitiveRawMeanValueCumulative x t / t ^ 2 ≤
      vaughanPrimitiveMeanConstant A *
        vaughanPrimitiveMeanAbelEnvelope x Q1 Q *
          vaughanPrimitiveMeanLogPower x := by
  have hsharp :=
    primitiveRawMeanValueAbelExpression_natUpper_le_sharp_of_psi
      hA hpsi hx hQ1 hQ hQsqrt
  have hlower := primitiveRawMeanValue_lowerBoundary_nonpos x
    (zero_le_one.trans hQ1)
  have henvelope :=
    vaughanPrimitiveMeanAbelSharpPolynomial_le_envelope x hQ1 hQ
  have hconstant : 0 ≤ vaughanPrimitiveMeanConstant A :=
    vaughanPrimitiveMeanConstant_nonneg A
  have hlogPower : 0 ≤ vaughanPrimitiveMeanLogPower x :=
    vaughanPrimitiveMeanLogPower_nonneg x
  calc
    (Q : ℝ)⁻¹ * primitiveRawMeanValueCumulative x Q -
          Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 +
          ∫ t in Set.Ioc Q1 (Q : ℝ),
            primitiveRawMeanValueCumulative x t / t ^ 2 ≤
        vaughanPrimitiveMeanConstant A *
            vaughanPrimitiveMeanAbelSharpPolynomial x Q1 (Q : ℝ) *
            vaughanPrimitiveMeanLogPower x -
          Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 := hsharp
    _ ≤ vaughanPrimitiveMeanConstant A *
        vaughanPrimitiveMeanAbelSharpPolynomial x Q1 (Q : ℝ) *
          vaughanPrimitiveMeanLogPower x := by
      linarith
    _ ≤ vaughanPrimitiveMeanConstant A *
        vaughanPrimitiveMeanAbelEnvelope x Q1 Q *
          vaughanPrimitiveMeanLogPower x :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left henvelope hconstant) hlogPower

theorem largeConductorCenteredMass_le_abelEnvelope_of_psi
    {A : ℝ} (hA : 1 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    (x Q R : ℕ) (hx : 4 ≤ x)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ))
    (hR : 1 ≤ R) (hRQ : R ≤ Q) :
    largeConductorCenteredMass x Q R ≤
      (5 * vaughanPrimitiveMeanConstant A) *
        vaughanPrimitiveMeanAbelEnvelope x (R : ℝ) Q *
          vaughanProgressionMeanLogPower x := by
  have hRreal : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hRQreal : (R : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hRQ
  have habelEq :
      (∑ d ∈ Finset.Ioc R Q,
          primitiveRawMeanValueWeight x d / (d : ℝ)) =
        (Q : ℝ)⁻¹ * primitiveRawMeanValueCumulative x Q -
          (R : ℝ)⁻¹ * primitiveRawMeanValueCumulative x R +
            ∫ t in Set.Ioc (R : ℝ) (Q : ℝ),
              primitiveRawMeanValueCumulative x t / t ^ 2 := by
    simpa only [Nat.floor_natCast] using
      (sum_meanValueWeight_div_eq_rawPrimitiveAbel_natUpper
        x Q (R : ℝ) hRreal hRQreal)
  have habelBound :=
    primitiveRawMeanValueAbelExpression_natUpper_le_envelope_of_psi
      hA hpsi hx hRreal hRQreal hQsqrt
  have hlog : 0 ≤ 5 * Real.log (x : ℝ) := by
    apply mul_nonneg (by norm_num)
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  calc
    largeConductorCenteredMass x Q R ≤
        (5 * Real.log (x : ℝ)) *
          ∑ d ∈ Finset.Ioc R Q,
            primitiveRawMeanValueWeight x d / (d : ℝ) :=
      largeConductorCenteredMass_le_five_log_meanValueInterval
        x Q R hx hQsqrt hR
    _ = (5 * Real.log (x : ℝ)) *
        ((Q : ℝ)⁻¹ * primitiveRawMeanValueCumulative x Q -
          (R : ℝ)⁻¹ * primitiveRawMeanValueCumulative x R +
            ∫ t in Set.Ioc (R : ℝ) (Q : ℝ),
              primitiveRawMeanValueCumulative x t / t ^ 2) := by rw [habelEq]
    _ ≤ (5 * Real.log (x : ℝ)) *
        (vaughanPrimitiveMeanConstant A *
          vaughanPrimitiveMeanAbelEnvelope x (R : ℝ) Q *
            vaughanPrimitiveMeanLogPower x) :=
      mul_le_mul_of_nonneg_left habelBound hlog
    _ = vaughanPrimitiveMeanConstant A *
        vaughanPrimitiveMeanAbelEnvelope x (R : ℝ) Q *
          ((5 * Real.log (x : ℝ)) *
            vaughanPrimitiveMeanLogPower x) := by ring
    _ = vaughanPrimitiveMeanConstant A *
        vaughanPrimitiveMeanAbelEnvelope x (R : ℝ) Q *
          (5 * vaughanProgressionMeanLogPower x) := by
      rw [five_log_mul_vaughanPrimitiveMeanLogPower]
    _ = (5 * vaughanPrimitiveMeanConstant A) *
        vaughanPrimitiveMeanAbelEnvelope x (R : ℝ) Q *
          vaughanProgressionMeanLogPower x := by ring

theorem largeConductorCenteredMass_le_abelEnvelope
    (x Q R : ℕ) (hx : 4 ≤ x)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ))
    (hR : 1 ≤ R) (hRQ : R ≤ Q) :
    largeConductorCenteredMass x Q R ≤
      (5 * vaughanPrimitiveMeanConstant
          (Real.log 4 + 4)) *
        vaughanPrimitiveMeanAbelEnvelope x (R : ℝ) Q *
          vaughanProgressionMeanLogPower x := by
  refine largeConductorCenteredMass_le_abelEnvelope_of_psi
    (A := Real.log 4 + 4) ?_ ?_ x Q R hx hQsqrt hR hRQ
  · have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  · intro z hz
    exact Chebyshev.psi_le_const_mul_self hz

end PrimeGap186
