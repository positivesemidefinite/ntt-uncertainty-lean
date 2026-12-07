/-
Adapted from OpenAI, PrimeGaps186 (Apache-2.0), commit 61340d0.
See LICENSE-Apache-2.0.txt and NOTICE-PrimeGaps186.md.
Ported selected declarations to Mathlib v4.32.1.
-/
import PrimeGap176.Upstream.VaughanPerron

/-! Dyadic bilinear estimates for the third and fourth Vaughan terms. -/

noncomputable section

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff

theorem sum_weighted_bilinearProductCutoffMaximum_subset_Ioc_le_akbaryHambrookBilinearConstant
    (Q m0 M n0 N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (sm sn : Finset ℕ)
    (hsm : sm ⊆ Finset.Ioc m0 (m0 + M))
    (hsn : sn ⊆ Finset.Ioc n0 (n0 + N))
    (a b : ℕ → ℂ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ psi : primitiveCharacters q,
          bilinearProductCutoffMaximum
            ((m0 + M) * (n0 + N)) q psi.1 sm sn a b) ≤
      akbaryHambrookBilinearConstant *
        Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2) *
        Real.log
          (2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ)) := by
  let K : ℕ := (m0 + M) * (n0 + N)
  let P : ℝ := (K : ℝ)
  let B : ℝ := Real.log (2 * P)
  let T : ℝ := akbaryHambrookPerronTime P
  let G : ℝ := Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
    Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
    Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
    Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2)
  let L : ℝ := ∑ q ∈ Finset.Ioc 0 Q,
    (q : ℝ) / (q.totient : ℝ) *
      ∑ psi : primitiveCharacters q,
        bilinearProductCutoffMaximum K q psi.1 sm sn a b
  have hK : 0 < K := Nat.mul_pos (by omega) (by omega)
  have hP : 1 ≤ P := by
    dsimp only [P]
    exact_mod_cast hK
  have hB : 0 < B := by
    dsimp only [B]
    exact Real.log_pos (by nlinarith)
  have hT : 0 < T :=
    akbaryHambrookPerronTime_pos hP
  have hregime : 1 ≤ T * B :=
    one_le_akbaryHambrookPerronTime_mul_log hP
  have hpre :=
    sum_weighted_bilinearProductCutoffMaximum_subset_Ioc_le_preoptimized
      Q m0 M n0 N hM hN sm sn hsm hsn a b hT hregime
  change L ≤ G *
    (2 / Real.pi * Real.log (Real.exp 1 * T * B) +
      2 * P * Real.sqrt P /
        (Real.pi * Real.log (4 / 3 : ℝ) * T)) at hpre
  have heq := akbaryHambrookPerronTime_error_le_bilinearConstant hP
  change 2 / Real.pi *
      (Real.log (Real.exp 1 * T * B) +
        P * Real.sqrt P / (Real.log (4 / 3 : ℝ) * T)) / B ≤
    akbaryHambrookBilinearConstant at heq
  have hraw := (div_le_iff₀ hB).mp heq
  have hcoefficient :
      2 / Real.pi * Real.log (Real.exp 1 * T * B) +
          2 * P * Real.sqrt P /
            (Real.pi * Real.log (4 / 3 : ℝ) * T) ≤
        akbaryHambrookBilinearConstant * B := by
    calc
      2 / Real.pi * Real.log (Real.exp 1 * T * B) +
          2 * P * Real.sqrt P /
            (Real.pi * Real.log (4 / 3 : ℝ) * T) =
          2 / Real.pi *
            (Real.log (Real.exp 1 * T * B) +
              P * Real.sqrt P /
                (Real.log (4 / 3 : ℝ) * T)) := by ring
      _ ≤ akbaryHambrookBilinearConstant * B := hraw
  have hfinal : L ≤ akbaryHambrookBilinearConstant * G * B := by
    calc
      L ≤ G *
          (2 / Real.pi * Real.log (Real.exp 1 * T * B) +
            2 * P * Real.sqrt P /
              (Real.pi * Real.log (4 / 3 : ℝ) * T)) := hpre
      _ ≤ G * (akbaryHambrookBilinearConstant * B) :=
        mul_le_mul_of_nonneg_left hcoefficient (by positivity)
      _ = akbaryHambrookBilinearConstant * G * B := by ring
  simpa only [L, G, B, P, K, mul_assoc] using hfinal

noncomputable def vaughanTwistedSumThreeLargeDyadicBlock
    (U V : ℝ) (x y q alpha : ℕ)
    (chi : DirichletCharacter ℂ q) : ℂ :=
  bilinearProductCutoffSum y q chi
    (vaughanThirdLargeDyadicIndices U V x alpha)
    (vaughanThirdLargeDyadicRIndices x alpha)
    (fun t ↦ ((vaughanThirdCoefficient U V t : ℝ) : ℂ))
    (fun _ ↦ 1)

theorem vaughanTwistedSumThreeLarge_eq_sum_dyadicBlocks
    {U V : ℝ} (hU : 1 ≤ U) (_hV : 1 ≤ V)
    {x y q : ℕ} (hy : y ≤ x)
    (chi : DirichletCharacter ℂ q) :
    vaughanTwistedSumThreeLarge U V y q chi =
      ∑ alpha ∈ vaughanThirdLargeDyadicExponents U V x,
        vaughanTwistedSumThreeLargeDyadicBlock U V x y q alpha chi := by
  let f : ℕ → ℂ := fun t ↦
    ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * chi t *
      dirichletCharacterIntervalSum 1 (y / t) q chi
  have hsupport : ∀ t ∈ vaughanThirdLargeIndices U V y,
      2 ≤ t ∧ t ≤ ⌊U * V⌋₊ := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htIcc, htU, htUV⟩
    have htOneReal : (1 : ℝ) < t := hU.trans_lt htU
    have htOne : 1 < t := by exact_mod_cast htOneReal
    exact ⟨by omega, Nat.le_floor htUV⟩
  have hactive_of_mem {alpha t : ℕ}
      (ht : t ∈ vaughanThirdLargeIndices U V y)
      (htBlock : t ∈ dyadicBlock alpha) :
      alpha ∈ vaughanThirdLargeDyadicExponents U V x := by
    rcases Finset.mem_filter.mp ht with ⟨htIcc, htU, htUV⟩
    have htTwo := (hsupport t ht).1
    have htFloor := (hsupport t ht).2
    have hlog := (mem_dyadicBlock_iff_log_pred_eq htTwo).mp htBlock
    have hpredLe : t - 1 ≤ ⌊U * V⌋₊ := by omega
    have hlogLe : Nat.log 2 (t - 1) ≤ Nat.log 2 ⌊U * V⌋₊ :=
      Nat.log_mono_right hpredLe
    have halphaRange : alpha ∈ dyadicExponentRange ⌊U * V⌋₊ := by
      rw [dyadicExponentRange, Finset.mem_range]
      rw [hlog] at hlogLe
      exact Nat.lt_succ_of_le hlogLe
    have htBlockBounds := Finset.mem_Ioc.mp htBlock
    have htUpper : t ≤ 2 * 2 ^ alpha := by
      simpa only [pow_succ, Nat.succ_eq_add_one, Nat.mul_comm] using
        htBlockBounds.2
    have hMltTReal : ((2 ^ alpha : ℕ) : ℝ) < t := by
      exact_mod_cast htBlockBounds.1
    have htUpperReal : (t : ℝ) ≤ 2 * (2 ^ alpha : ℕ) := by
      exact_mod_cast htUpper
    rw [vaughanThirdLargeDyadicExponents, Finset.mem_filter]
    refine ⟨halphaRange, ?_⟩
    dsimp only
    refine ⟨by linarith, hMltTReal.le.trans htUV, ?_⟩
    exact htBlockBounds.1.trans_le ((Finset.mem_Icc.mp htIcc).2.trans hy)
  have hactiveSubset :
      vaughanThirdLargeDyadicExponents U V x ⊆
        dyadicExponentRange ⌊U * V⌋₊ := by
    intro alpha halpha
    exact (Finset.mem_filter.mp
      (by simpa only [vaughanThirdLargeDyadicExponents] using halpha)).1
  have hblock_eq (alpha : ℕ) :
      (∑ t ∈ (vaughanThirdLargeIndices U V y).filter
          (fun t ↦ t ∈ dyadicBlock alpha), f t) =
        vaughanTwistedSumThreeLargeDyadicBlock U V x y q alpha chi := by
    let M := 2 ^ alpha
    let sm := vaughanThirdLargeDyadicIndices U V x alpha
    let sy := (vaughanThirdLargeIndices U V y).filter
      (fun t ↦ t ∈ dyadicBlock alpha)
    let sn := vaughanThirdLargeDyadicRIndices x alpha
    have hsySubset : sy ⊆ sm := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htLarge, htBlock⟩
      rcases Finset.mem_filter.mp htLarge with ⟨htIcc, htCutoffs⟩
      change t ∈ vaughanThirdLargeIndices U V x ∩ dyadicBlock alpha
      rw [Finset.mem_inter]
      refine ⟨Finset.mem_filter.mpr ⟨?_, htCutoffs⟩, htBlock⟩
      exact Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp htIcc).1, (Finset.mem_Icc.mp htIcc).2.trans hy⟩
    have hinner (t : ℕ) (ht : t ∈ sm) :
        sn.filter (fun r ↦ t * r ≤ y) = Finset.Icc 1 (y / t) := by
      rcases Finset.mem_inter.mp
        (by simpa only [sm, vaughanThirdLargeDyadicIndices] using ht) with
        ⟨htLarge, htBlock⟩
      have htPos : 0 < t := (Finset.mem_Icc.mp
        (Finset.mem_filter.mp htLarge).1).1
      have hMPos : 0 < M := by
        dsimp only [M]
        positivity
      have hMltT : M < t := (Finset.mem_Ioc.mp
        (by simpa only [M, dyadicBlock] using htBlock)).1
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc, sn,
        vaughanThirdLargeDyadicRIndices]
      constructor
      · rintro ⟨⟨hrPos, _hrX⟩, htr⟩
        refine ⟨hrPos, ?_⟩
        exact (Nat.le_div_iff_mul_le htPos).mpr
          (by simpa only [Nat.mul_comm] using htr)
      · rintro ⟨hrPos, hry⟩
        have htr : t * r ≤ y := by
          simpa only [Nat.mul_comm] using
            (Nat.le_div_iff_mul_le htPos).mp hry
        have hMr : M * r ≤ x := by
          calc
            M * r ≤ t * r := Nat.mul_le_mul_right r hMltT.le
            _ ≤ y := htr
            _ ≤ x := hy
        refine ⟨⟨hrPos, ?_⟩, htr⟩
        exact (Nat.le_div_iff_mul_le hMPos).mpr
          (by simpa only [M, Nat.mul_comm] using hMr)
    have hsumInner (t : ℕ) (ht : t ∈ sm) :
        (∑ r ∈ sn.filter (fun r ↦ t * r ≤ y),
          ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * 1 * chi (t * r)) =
          f t := by
      rw [hinner t ht]
      simp only [f, dirichletCharacterIntervalSum, mul_one, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _hr
      rw [map_mul]
      ring
    have hsumSubset :
        (∑ t ∈ sm, f t) = ∑ t ∈ sy, f t := by
      symm
      apply Finset.sum_subset hsySubset
      intro t htSm htNotSy
      rcases Finset.mem_inter.mp
        (by simpa only [sm, vaughanThirdLargeDyadicIndices] using htSm) with
        ⟨htLarge, htBlock⟩
      have htNotLarge : t ∉ vaughanThirdLargeIndices U V y := by
        intro htLargeY
        exact htNotSy (Finset.mem_filter.mpr ⟨htLargeY, htBlock⟩)
      have hyt : y < t := by
        by_contra hnot
        apply htNotLarge
        rcases Finset.mem_filter.mp htLarge with ⟨htIcc, htCutoffs⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp htIcc).1, Nat.le_of_not_gt hnot⟩, htCutoffs⟩
      simp only [f, dirichletCharacterIntervalSum, Nat.div_eq_of_lt hyt]
      simp
    symm
    calc
      vaughanTwistedSumThreeLargeDyadicBlock U V x y q alpha chi =
          ∑ t ∈ sm, ∑ r ∈ sn.filter (fun r ↦ t * r ≤ y),
            ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * 1 * chi (t * r) := by
        rfl
      _ = ∑ t ∈ sm, f t := by
        apply Finset.sum_congr rfl
        intro t ht
        exact hsumInner t ht
      _ = ∑ t ∈ sy, f t := hsumSubset
      _ = ∑ t ∈ (vaughanThirdLargeIndices U V y).filter
          (fun t ↦ t ∈ dyadicBlock alpha), f t := rfl
  change (∑ t ∈ vaughanThirdLargeIndices U V y, f t) = _
  calc
    (∑ t ∈ vaughanThirdLargeIndices U V y, f t) =
        ∑ alpha ∈ dyadicExponentRange ⌊U * V⌋₊,
          ∑ t ∈ (vaughanThirdLargeIndices U V y).filter
            (fun t ↦ t ∈ dyadicBlock alpha), f t :=
      sum_eq_sum_dyadicBlocks (vaughanThirdLargeIndices U V y) hsupport f
    _ = ∑ alpha ∈ vaughanThirdLargeDyadicExponents U V x,
        ∑ t ∈ (vaughanThirdLargeIndices U V y).filter
          (fun t ↦ t ∈ dyadicBlock alpha), f t := by
      symm
      apply Finset.sum_subset hactiveSubset
      intro alpha halphaRange halphaNotActive
      apply Finset.sum_eq_zero
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htLarge, htBlock⟩
      exact False.elim (halphaNotActive (hactive_of_mem htLarge htBlock))
    _ = ∑ alpha ∈ vaughanThirdLargeDyadicExponents U V x,
        vaughanTwistedSumThreeLargeDyadicBlock U V x y q alpha chi := by
      apply Finset.sum_congr rfl
      intro alpha _halpha
      exact hblock_eq alpha

noncomputable def vaughanThirdLargeDyadicBlockMaximum
    (U V : ℝ) (x q alpha : ℕ)
    (chi : DirichletCharacter ℂ q) : ℝ :=
  let M := 2 ^ alpha
  let R := x / M
  bilinearProductCutoffMaximum ((M + M) * R) q chi
    (vaughanThirdLargeDyadicIndices U V x alpha)
    (vaughanThirdLargeDyadicRIndices x alpha)
    (fun t ↦ ((vaughanThirdCoefficient U V t : ℝ) : ℂ))
    (fun _ ↦ 1)

theorem norm_vaughanTwistedSumThreeLargeDyadicBlock_le_maximum
    {U V : ℝ} {x y q alpha : ℕ}
    (halpha : alpha ∈ vaughanThirdLargeDyadicExponents U V x)
    (hy : y ∈ Finset.Icc 1 x)
    (chi : DirichletCharacter ℂ q) :
    ‖vaughanTwistedSumThreeLargeDyadicBlock U V x y q alpha chi‖ ≤
      vaughanThirdLargeDyadicBlockMaximum U V x q alpha chi := by
  have hMlt : 2 ^ alpha < x := by
    rcases Finset.mem_filter.mp halpha with ⟨_halphaRange, halphaBounds⟩
    dsimp only at halphaBounds
    exact halphaBounds.2.2
  have hyCap : y ∈
      Finset.Icc 1 ((2 ^ alpha + 2 ^ alpha) * (x / 2 ^ alpha)) :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hy).1,
      (Finset.mem_Icc.mp hy).2.trans
        (le_two_mul_pow_two_mul_div_of_pow_two_lt hMlt)⟩
  simpa only [vaughanTwistedSumThreeLargeDyadicBlock,
      vaughanThirdLargeDyadicBlockMaximum] using
    norm_bilinearProductCutoffSum_le_maximum
      ((2 ^ alpha + 2 ^ alpha) * (x / 2 ^ alpha)) q chi
      (vaughanThirdLargeDyadicIndices U V x alpha)
      (vaughanThirdLargeDyadicRIndices x alpha)
      (fun t ↦ ((vaughanThirdCoefficient U V t : ℝ) : ℂ))
      (fun _ ↦ (1 : ℂ)) hyCap

theorem vaughanTwistedSumThreeLargeEndpointMaximum_le_sum_dyadicBlockMaximum
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    {x q : ℕ} (hx : 1 ≤ x)
    (chi : DirichletCharacter ℂ q) :
    vaughanTwistedSumThreeLargeEndpointMaximum U V x q chi ≤
      ∑ alpha ∈ vaughanThirdLargeDyadicExponents U V x,
        vaughanThirdLargeDyadicBlockMaximum U V x q alpha chi := by
  rw [vaughanTwistedSumThreeLargeEndpointMaximum, dif_pos hx]
  apply Finset.sup'_le
  intro y hy
  rw [vaughanTwistedSumThreeLarge_eq_sum_dyadicBlocks
    hU hV (Finset.mem_Icc.mp hy).2 chi]
  calc
    ‖∑ alpha ∈ vaughanThirdLargeDyadicExponents U V x,
        vaughanTwistedSumThreeLargeDyadicBlock U V x y q alpha chi‖ ≤
        ∑ alpha ∈ vaughanThirdLargeDyadicExponents U V x,
          ‖vaughanTwistedSumThreeLargeDyadicBlock U V x y q alpha chi‖ :=
      norm_sum_le _ _
    _ ≤ ∑ alpha ∈ vaughanThirdLargeDyadicExponents U V x,
        vaughanThirdLargeDyadicBlockMaximum U V x q alpha chi := by
      apply Finset.sum_le_sum
      intro alpha halpha
      exact norm_vaughanTwistedSumThreeLargeDyadicBlock_le_maximum
        halpha hy chi

noncomputable def vaughanTwistedSumFourDyadicBlock
    (U V : ℝ) (x y q alpha : ℕ)
    (chi : DirichletCharacter ℂ q) : ℂ :=
  -bilinearProductCutoffSum y q chi
    (vaughanFourthDyadicMIndices U V x alpha)
    (vaughanFourthDyadicKIndices V x alpha)
    (fun m ↦ ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))
    (fun k ↦ ((vaughanFourthCoefficient V k : ℝ) : ℂ))

theorem vaughanTwistedSumFour_eq_sum_dyadicBlocks
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    {x y q : ℕ} (hy : y ≤ x)
    (chi : DirichletCharacter ℂ q) :
    vaughanTwistedSumFour U V y q chi =
      ∑ alpha ∈ vaughanFourthDyadicExponents U V x,
        vaughanTwistedSumFourDyadicBlock U V x y q alpha chi := by
  let source : Finset ℕ :=
    (Finset.Icc 1 y).filter (fun m : ℕ ↦ U < (m : ℝ))
  let s : Finset ℕ :=
    (Finset.Icc 1 y).filter (fun m : ℕ ↦
      U < (m : ℝ) ∧ (m : ℝ) ≤ (x : ℝ) / V)
  let f : ℕ → ℕ → ℂ := fun m k ↦
    ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
      ((vaughanFourthCoefficient V k : ℝ) : ℂ) * chi (m * k)
  let g : ℕ → ℂ := fun m ↦
    ∑ k ∈ (Finset.Icc 1 (y / m)).filter
      (fun k : ℕ ↦ V < (k : ℝ)), f m k
  have hVpos : 0 < V := zero_lt_one.trans_le hV
  have hs_eq :
      s = source.filter (fun m : ℕ ↦ (m : ℝ) ≤ (x : ℝ) / V) := by
    ext m
    simp only [s, source, Finset.mem_filter]
    tauto
  have hsource : (∑ m ∈ source, g m) = ∑ m ∈ s, g m := by
    rw [hs_eq]
    symm
    apply Finset.sum_filter_of_ne
    intro m hm hgm
    by_contra hmCap
    have hmPos : 0 < m := (Finset.mem_Icc.mp
      (Finset.mem_filter.mp (by simpa only [source] using hm)).1).1
    have hzero : g m = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkIcc, hkV⟩
      have hmk : m * k ≤ y := by
        simpa only [Nat.mul_comm] using
          (Nat.le_div_iff_mul_le hmPos).mp (Finset.mem_Icc.mp hkIcc).2
      have hmkReal : ((m * k : ℕ) : ℝ) ≤ (x : ℝ) := by
        exact_mod_cast hmk.trans hy
      have hmV : (m : ℝ) * V < ((m * k : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        exact mul_lt_mul_of_pos_left hkV (Nat.cast_pos.mpr hmPos)
      have hmLt : (m : ℝ) < (x : ℝ) / V :=
        (lt_div_iff₀ hVpos).2 (hmV.trans_le hmkReal)
      exact False.elim (hmCap hmLt.le)
    exact hgm hzero
  have hsupport : ∀ m ∈ s,
      2 ≤ m ∧ m ≤ ⌊(x : ℝ) / V⌋₊ := by
    intro m hm
    rcases Finset.mem_filter.mp (by simpa only [s] using hm) with
      ⟨hmIcc, hmU, hmCap⟩
    have hmOneReal : (1 : ℝ) < m := hU.trans_lt hmU
    have hmOne : 1 < m := by exact_mod_cast hmOneReal
    exact ⟨by omega, Nat.le_floor hmCap⟩
  have hactive_of_mem {alpha m : ℕ}
      (hm : m ∈ s) (hmBlock : m ∈ dyadicBlock alpha) :
      alpha ∈ vaughanFourthDyadicExponents U V x := by
    rcases Finset.mem_filter.mp (by simpa only [s] using hm) with
      ⟨_hmIcc, hmU, hmCap⟩
    have hmTwo := (hsupport m hm).1
    have hmFloor := (hsupport m hm).2
    have hlog := (mem_dyadicBlock_iff_log_pred_eq hmTwo).mp hmBlock
    have hpredLe : m - 1 ≤ ⌊(x : ℝ) / V⌋₊ := by omega
    have hlogLe :
        Nat.log 2 (m - 1) ≤ Nat.log 2 ⌊(x : ℝ) / V⌋₊ :=
      Nat.log_mono_right hpredLe
    have halphaRange :
        alpha ∈ dyadicExponentRange ⌊(x : ℝ) / V⌋₊ := by
      rw [dyadicExponentRange, Finset.mem_range]
      rw [hlog] at hlogLe
      exact Nat.lt_succ_of_le hlogLe
    have hmBlockBounds := Finset.mem_Ioc.mp hmBlock
    have hmUpper : m ≤ 2 * 2 ^ alpha := by
      simpa only [dyadicBlock, pow_succ, Nat.succ_eq_add_one,
        Nat.mul_comm] using hmBlockBounds.2
    have hMltMReal : ((2 ^ alpha : ℕ) : ℝ) < m := by
      exact_mod_cast hmBlockBounds.1
    have hmUpperReal : (m : ℝ) ≤ 2 * (2 ^ alpha : ℕ) := by
      exact_mod_cast hmUpper
    rw [vaughanFourthDyadicExponents, Finset.mem_filter]
    refine ⟨halphaRange, ?_⟩
    dsimp only
    exact ⟨by linarith, hMltMReal.trans_le hmCap⟩
  have hactiveSubset :
      vaughanFourthDyadicExponents U V x ⊆
        dyadicExponentRange ⌊(x : ℝ) / V⌋₊ := by
    intro alpha halpha
    exact (Finset.mem_filter.mp
      (by simpa only [vaughanFourthDyadicExponents] using halpha)).1
  have hblock_eq (alpha : ℕ) :
      -(∑ m ∈ s.filter (fun m ↦ m ∈ dyadicBlock alpha), g m) =
        vaughanTwistedSumFourDyadicBlock U V x y q alpha chi := by
    let M : ℕ := 2 ^ alpha
    let sm := vaughanFourthDyadicMIndices U V x alpha
    let sy := s.filter (fun m ↦ m ∈ dyadicBlock alpha)
    let sn := vaughanFourthDyadicKIndices V x alpha
    have hsySubset : sy ⊆ sm := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmS, hmBlock⟩
      rcases Finset.mem_filter.mp (by simpa only [s] using hmS) with
        ⟨_hmIcc, hmCuts⟩
      exact Finset.mem_filter.mpr ⟨hmBlock, hmCuts⟩
    have hinner (m : ℕ) (hm : m ∈ sm) :
        sn.filter (fun k ↦ m * k ≤ y) =
          (Finset.Icc 1 (y / m)).filter (fun k : ℕ ↦ V < (k : ℝ)) := by
      rcases Finset.mem_filter.mp
        (by simpa only [sm, vaughanFourthDyadicMIndices] using hm) with
        ⟨hmBlock, _hmCuts⟩
      have hMltM : M < m := (Finset.mem_Ioc.mp
        (by simpa only [M, dyadicBlock] using hmBlock)).1
      have hmPos : 0 < m := by
        have hMPos : 0 < M := by
          dsimp only [M]
          positivity
        exact hMPos.trans hMltM
      have hMPos : 0 < M := by
        dsimp only [M]
        positivity
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc,
        sn, vaughanFourthDyadicKIndices]
      constructor
      · rintro ⟨⟨⟨hkPos, _hkX⟩, hkV⟩, hmk⟩
        refine ⟨⟨hkPos, ?_⟩, hkV⟩
        exact (Nat.le_div_iff_mul_le hmPos).mpr
          (by simpa only [Nat.mul_comm] using hmk)
      · rintro ⟨⟨hkPos, hky⟩, hkV⟩
        have hmk : m * k ≤ y := by
          simpa only [Nat.mul_comm] using
            (Nat.le_div_iff_mul_le hmPos).mp hky
        have hMk : M * k ≤ x := by
          calc
            M * k ≤ m * k := Nat.mul_le_mul_right k hMltM.le
            _ ≤ y := hmk
            _ ≤ x := hy
        refine ⟨⟨⟨hkPos, ?_⟩, hkV⟩, hmk⟩
        exact (Nat.le_div_iff_mul_le hMPos).mpr
          (by simpa only [M, Nat.mul_comm] using hMk)
    have hsumInner (m : ℕ) (hm : m ∈ sm) :
        (∑ k ∈ sn.filter (fun k ↦ m * k ≤ y), f m k) = g m := by
      rw [hinner m hm]
    have hsumSubset : (∑ m ∈ sm, g m) = ∑ m ∈ sy, g m := by
      symm
      apply Finset.sum_subset hsySubset
      intro m hmSm hmNotSy
      rcases Finset.mem_filter.mp
        (by simpa only [sm, vaughanFourthDyadicMIndices] using hmSm) with
        ⟨hmBlock, hmCuts⟩
      have hmNotS : m ∉ s := by
        intro hmS
        exact hmNotSy (Finset.mem_filter.mpr ⟨hmS, hmBlock⟩)
      have hym : y < m := by
        by_contra hnot
        apply hmNotS
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr
            ⟨by
              have hMPos : 0 < (2 ^ alpha : ℕ) := by positivity
              exact hMPos.trans (Finset.mem_Ioc.mp
                (by simpa only [dyadicBlock] using hmBlock)).1,
              Nat.le_of_not_gt hnot⟩,
            hmCuts⟩
      simp only [g, Nat.div_eq_of_lt hym]
      simp
    symm
    calc
      vaughanTwistedSumFourDyadicBlock U V x y q alpha chi =
          -(∑ m ∈ sm, ∑ k ∈ sn.filter (fun k ↦ m * k ≤ y), f m k) := by
        rfl
      _ = -(∑ m ∈ sm, g m) := by
        apply congrArg Neg.neg
        apply Finset.sum_congr rfl
        intro m hm
        exact hsumInner m hm
      _ = -(∑ m ∈ sy, g m) := congrArg Neg.neg hsumSubset
      _ = -(∑ m ∈ s.filter (fun m ↦ m ∈ dyadicBlock alpha), g m) := rfl
  rw [vaughanTwistedSumFour_eq_nestedFactorSum]
  change -(∑ m ∈ source, g m) = _
  rw [hsource]
  calc
    -(∑ m ∈ s, g m) =
        ∑ alpha ∈ dyadicExponentRange ⌊(x : ℝ) / V⌋₊,
          -(∑ m ∈ s.filter (fun m ↦ m ∈ dyadicBlock alpha), g m) := by
      rw [sum_eq_sum_dyadicBlocks s hsupport g]
      rw [← Finset.sum_neg_distrib]
    _ = ∑ alpha ∈ vaughanFourthDyadicExponents U V x,
        -(∑ m ∈ s.filter (fun m ↦ m ∈ dyadicBlock alpha), g m) := by
      symm
      apply Finset.sum_subset hactiveSubset
      intro alpha halphaRange halphaNotActive
      apply neg_eq_zero.mpr
      apply Finset.sum_eq_zero
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmS, hmBlock⟩
      exact False.elim (halphaNotActive (hactive_of_mem hmS hmBlock))
    _ = ∑ alpha ∈ vaughanFourthDyadicExponents U V x,
        vaughanTwistedSumFourDyadicBlock U V x y q alpha chi := by
      apply Finset.sum_congr rfl
      intro alpha _halpha
      exact hblock_eq alpha

noncomputable def vaughanFourthDyadicBlockMaximum
    (U V : ℝ) (x q alpha : ℕ)
    (chi : DirichletCharacter ℂ q) : ℝ :=
  let M := 2 ^ alpha
  let R := x / M
  bilinearProductCutoffMaximum ((M + M) * R) q chi
    (vaughanFourthDyadicMIndices U V x alpha)
    (vaughanFourthDyadicKIndices V x alpha)
    (fun m ↦ ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))
    (fun k ↦ ((vaughanFourthCoefficient V k : ℝ) : ℂ))

theorem norm_vaughanTwistedSumFourDyadicBlock_le_maximum
    {U V : ℝ} {x y q alpha : ℕ}
    (hV : 1 ≤ V)
    (halpha : alpha ∈ vaughanFourthDyadicExponents U V x)
    (hy : y ∈ Finset.Icc 1 x)
    (chi : DirichletCharacter ℂ q) :
    ‖vaughanTwistedSumFourDyadicBlock U V x y q alpha chi‖ ≤
      vaughanFourthDyadicBlockMaximum U V x q alpha chi := by
  have hMltReal : ((2 ^ alpha : ℕ) : ℝ) < (x : ℝ) := by
    rcases Finset.mem_filter.mp halpha with ⟨_halphaRange, halphaBounds⟩
    dsimp only at halphaBounds
    have hVpos : 0 < V := lt_of_lt_of_le zero_lt_one hV
    calc
      ((2 ^ alpha : ℕ) : ℝ) < (x : ℝ) / V := halphaBounds.2
      _ ≤ (x : ℝ) := by
        rw [div_le_iff₀ hVpos]
        nlinarith
  have hMlt : 2 ^ alpha < x := by exact_mod_cast hMltReal
  have hyCap : y ∈
      Finset.Icc 1 ((2 ^ alpha + 2 ^ alpha) * (x / 2 ^ alpha)) :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hy).1,
      (Finset.mem_Icc.mp hy).2.trans
        (le_two_mul_pow_two_mul_div_of_pow_two_lt hMlt)⟩
  simpa only [vaughanTwistedSumFourDyadicBlock,
      vaughanFourthDyadicBlockMaximum, norm_neg] using
    norm_bilinearProductCutoffSum_le_maximum
      ((2 ^ alpha + 2 ^ alpha) * (x / 2 ^ alpha)) q chi
      (vaughanFourthDyadicMIndices U V x alpha)
      (vaughanFourthDyadicKIndices V x alpha)
      (fun m ↦ ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))
      (fun k ↦ ((vaughanFourthCoefficient V k : ℝ) : ℂ)) hyCap

theorem vaughanTwistedSumFourEndpointMaximum_le_sum_dyadicBlockMaximum
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    {x q : ℕ} (hx : 1 ≤ x)
    (chi : DirichletCharacter ℂ q) :
    vaughanTwistedSumFourEndpointMaximum U V x q chi ≤
      ∑ alpha ∈ vaughanFourthDyadicExponents U V x,
        vaughanFourthDyadicBlockMaximum U V x q alpha chi := by
  rw [vaughanTwistedSumFourEndpointMaximum, dif_pos hx]
  apply Finset.sup'_le
  intro y hy
  rw [vaughanTwistedSumFour_eq_sum_dyadicBlocks
    hU hV (Finset.mem_Icc.mp hy).2 chi]
  calc
    ‖∑ alpha ∈ vaughanFourthDyadicExponents U V x,
        vaughanTwistedSumFourDyadicBlock U V x y q alpha chi‖ ≤
        ∑ alpha ∈ vaughanFourthDyadicExponents U V x,
          ‖vaughanTwistedSumFourDyadicBlock U V x y q alpha chi‖ :=
      norm_sum_le _ _
    _ ≤ ∑ alpha ∈ vaughanFourthDyadicExponents U V x,
        vaughanFourthDyadicBlockMaximum U V x q alpha chi := by
      apply Finset.sum_le_sum
      intro alpha halpha
      exact norm_vaughanTwistedSumFourDyadicBlock_le_maximum
        hV halpha hy chi

theorem sum_weighted_vaughanFourthDyadicBlockMaximum_le_of_psi
    {A U V : ℝ} {x Q alpha : ℕ}
    (hA : 0 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    (_hx : 1 ≤ x) (_hU : 1 ≤ U) (hV : 1 ≤ V)
    (halpha : alpha ∈ vaughanFourthDyadicExponents U V x) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanFourthDyadicBlockMaximum U V x q alpha chi) ≤
      vaughanFourthBlockConstant A *
        ((x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (2 ^ alpha : ℕ)) +
          (Q : ℝ) * (x : ℝ) /
            Real.sqrt ((2 ^ alpha : ℕ) : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
        Real.sqrt (Real.log (2 * ((2 ^ alpha : ℕ) : ℝ))) *
        Real.log (Real.exp 3 * V) * Real.log (4 * (x : ℝ)) := by
  classical
  let M : ℕ := 2 ^ alpha
  let R : ℕ := x / M
  have hM : 0 < M := by positivity
  have hMReal : 0 < (M : ℝ) := by exact_mod_cast hM
  rcases Finset.mem_filter.mp halpha with
    ⟨_halphaRange, _hMlower, hMupper⟩
  change (M : ℝ) < (x : ℝ) / V at hMupper
  have hVpos : 0 < V := zero_lt_one.trans_le hV
  have hQuotientLeX : (x : ℝ) / V ≤ (x : ℝ) := by
    apply (div_le_iff₀ hVpos).2
    nlinarith [show (0 : ℝ) ≤ (x : ℝ) by positivity]
  have hMltReal : (M : ℝ) < (x : ℝ) := hMupper.trans_le hQuotientLeX
  have hMlt : M < x := by exact_mod_cast hMltReal
  have hR : 0 < R := Nat.div_pos hMlt.le hM
  have hsm : vaughanFourthDyadicMIndices U V x alpha ⊆
      Finset.Ioc M (M + M) := by
    intro m hm
    have hmBlock := (Finset.mem_filter.mp hm).1
    rw [dyadicBlock, Finset.mem_Ioc] at hmBlock
    rw [Finset.mem_Ioc]
    constructor
    · simpa only [M] using hmBlock.1
    · calc
        m ≤ 2 ^ (alpha + 1) := hmBlock.2
        _ = M + M := by
          rw [pow_succ]
          dsimp only [M]
          omega
  have hsn : vaughanFourthDyadicKIndices V x alpha ⊆
      Finset.Ioc 0 (0 + R) := by
    intro k hk
    have hkIoc := (Finset.mem_filter.mp hk).1
    rw [Finset.mem_Ioc]
    constructor
    · exact (Finset.mem_Ioc.mp hkIoc).1
    · simpa only [vaughanFourthDyadicKIndices, R, M, zero_add] using
        (Finset.mem_Ioc.mp hkIoc).2
  have hblock :=
    sum_weighted_bilinearProductCutoffMaximum_subset_Ioc_le_akbaryHambrookBilinearConstant
      Q M M 0 R hM hR
      (vaughanFourthDyadicMIndices U V x alpha)
      (vaughanFourthDyadicKIndices V x alpha)
      hsm hsn
      (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ))
      (fun k ↦ (vaughanFourthCoefficient V k : ℂ))
  have hraw :
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanFourthDyadicBlockMaximum U V x q alpha chi) ≤
        akbaryHambrookBilinearConstant *
          Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
          Real.sqrt ((R : ℝ) + (Q : ℝ) ^ 2) *
          Real.sqrt (∑ m ∈ vaughanFourthDyadicMIndices U V x alpha,
            ‖(ArithmeticFunction.vonMangoldt m : ℂ)‖ ^ 2) *
          Real.sqrt (∑ k ∈ vaughanFourthDyadicKIndices V x alpha,
            ‖(vaughanFourthCoefficient V k : ℂ)‖ ^ 2) *
          Real.log (2 * (((M + M) * R : ℕ) : ℝ)) := by
    simpa only [vaughanFourthDyadicBlockMaximum, M, R, zero_add] using hblock
  have hmEnergy :=
    sqrt_sum_norm_sq_vonMangoldt_vaughanFourthDyadic_le_of_psi
      (A := A) (U := U) (V := V) hA hpsi x alpha
  have hkEnergy :=
    sqrt_sum_norm_sq_vaughanFourthCoefficient_dyadic_le
      (V := V) (x := x) (alpha := alpha) hV
  have hMRNat : M * R ≤ x := by
    simpa only [R, Nat.mul_comm] using Nat.div_mul_le_self x M
  have hMR : (M : ℝ) * (R : ℝ) ≤ (x : ℝ) := by exact_mod_cast hMRNat
  have hcap :
      2 * ((((M + M) * R : ℕ) : ℝ)) ≤ 4 * (x : ℝ) := by
    norm_num only [Nat.cast_mul, Nat.cast_add]
    nlinarith
  have hlogCap :
      Real.log (2 * ((((M + M) * R : ℕ) : ℝ))) ≤
        Real.log (4 * (x : ℝ)) :=
    Real.log_le_log (by positivity) hcap
  have hRle : (R : ℝ) ≤ (x : ℝ) / (M : ℝ) := by
    simpa only [R] using
      (Nat.cast_div_le (α := ℝ) (m := x) (n := M))
  have hsqrtR : Real.sqrt (R : ℝ) ≤
      Real.sqrt ((x : ℝ) / (M : ℝ)) := Real.sqrt_le_sqrt hRle
  have hsqrtAddM :
      Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) ≤
        Real.sqrt (M : ℝ) + (Q : ℝ) := by
    simpa only [← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg Q)] using
      Real.rpow_add_le_add_rpow (Nat.cast_nonneg M) (sq_nonneg (Q : ℝ))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsqrtAddR :
      Real.sqrt ((R : ℝ) + (Q : ℝ) ^ 2) ≤
        Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ) := by
    refine le_trans ?_ (_root_.add_le_add hsqrtR le_rfl)
    simpa only [← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg Q)] using
      Real.rpow_add_le_add_rpow (Nat.cast_nonneg R) (sq_nonneg (Q : ℝ))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hLogM : 0 ≤ Real.log (2 * (M : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * M by omega))
  have hLogV : 0 ≤ Real.log (Real.exp 3 * V) := by
    apply Real.log_nonneg
    have hExp : 1 ≤ Real.exp (3 : ℝ) :=
      (Real.one_le_exp_iff).2 (by norm_num)
    nlinarith [mul_pos (Real.exp_pos 3) hVpos]
  have hLogX : 0 ≤ Real.log (4 * (x : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * x by omega))
  have hLogK : 0 ≤
      Real.log (2 * ((((M + M) * R : ℕ) : ℝ))) :=
    Real.log_nonneg (by
      have hKpos : 0 < (M + M) * R := Nat.mul_pos (by omega) hR
      exact_mod_cast (show 1 ≤ 2 * ((M + M) * R) by omega))
  have hstage :
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanFourthDyadicBlockMaximum U V x q alpha chi) ≤
        akbaryHambrookBilinearConstant *
          (Real.sqrt (M : ℝ) + (Q : ℝ)) *
          (Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ)) *
          (Real.sqrt 2 * Real.sqrt A * Real.sqrt (M : ℝ) *
            Real.sqrt (Real.log (2 * (M : ℝ)))) *
          (2 / Real.sqrt 3 *
            Real.sqrt ((x : ℝ) / (M : ℝ)) *
            Real.log (Real.exp 3 * V)) *
          Real.log (4 * (x : ℝ)) := by
    calc
      _ ≤ akbaryHambrookBilinearConstant *
          Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
          Real.sqrt ((R : ℝ) + (Q : ℝ) ^ 2) *
          (Real.sqrt 2 * Real.sqrt A * Real.sqrt (M : ℝ) *
            Real.sqrt (Real.log (2 * (M : ℝ)))) *
          (2 / Real.sqrt 3 *
            Real.sqrt ((x : ℝ) / (M : ℝ)) *
            Real.log (Real.exp 3 * V)) *
          Real.log (2 * ((((M + M) * R : ℕ) : ℝ))) := by
        exact hraw.trans (by
          gcongr
          all_goals positivity [akbaryHambrookBilinearConstant_pos])
      _ ≤ _ := by
        gcongr <;> positivity [akbaryHambrookBilinearConstant_pos]
  have hscalar :
      (Real.sqrt (M : ℝ) + (Q : ℝ)) *
          (Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ)) *
          Real.sqrt (M : ℝ) * Real.sqrt ((x : ℝ) / (M : ℝ)) =
        (x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
          (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) := by
    rw [Real.sqrt_div (Nat.cast_nonneg x), Real.sqrt_mul (Nat.cast_nonneg x)]
    field_simp [Real.sqrt_ne_zero'.2 hMReal]
    ring_nf
    rw [Real.sq_sqrt (Nat.cast_nonneg x)]
  calc
    _ ≤ akbaryHambrookBilinearConstant *
        (Real.sqrt (M : ℝ) + (Q : ℝ)) *
        (Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ)) *
        (Real.sqrt 2 * Real.sqrt A * Real.sqrt (M : ℝ) *
          Real.sqrt (Real.log (2 * (M : ℝ)))) *
        (2 / Real.sqrt 3 *
          Real.sqrt ((x : ℝ) / (M : ℝ)) *
          Real.log (Real.exp 3 * V)) *
        Real.log (4 * (x : ℝ)) := hstage
    _ = vaughanFourthBlockConstant A *
        ((x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
          (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
        Real.sqrt (Real.log (2 * (M : ℝ))) *
        Real.log (Real.exp 3 * V) * Real.log (4 * (x : ℝ)) := by
      rw [← hscalar]
      unfold vaughanFourthBlockConstant
      ring
    _ = _ := by rfl

theorem sum_weightedPrimitiveVaughanTwistedSumFourEndpointMaximum_le_sum_dyadicBlockMaximum
    {U V : ℝ} {x Q : ℕ}
    (hx : 1 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanTwistedSumFourEndpointMaximum U V x q chi.1) ≤
      ∑ alpha ∈ vaughanFourthDyadicExponents U V x,
        ∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : primitiveCharacters q,
              vaughanFourthDyadicBlockMaximum U V x q alpha chi.1 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun chi _ ↦
    vaughanTwistedSumFourEndpointMaximum_le_sum_dyadicBlockMaximum
      hU hV hx chi.1) (by positivity)

theorem sum_weightedPrimitiveVaughanTwistedSumFourEndpointMaximum_le_of_psi
    {A U V : ℝ} {x Q : ℕ}
    (hA : 0 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    (hx : 1 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanTwistedSumFourEndpointMaximum U V x q chi.1) ≤
      vaughanFourthBlockConstant A / Real.log 2 *
        ((x : ℝ) + (Q : ℝ) * (x : ℝ) / Real.sqrt V +
          Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
        (vaughanFourthScaleLog V x * Real.sqrt (vaughanFourthScaleLog V x)) *
        Real.log (Real.exp 3 * V) * Real.log (4 * (x : ℝ)) := by
  classical
  let scales := vaughanFourthDyadicExponents U V x
  let B : ℝ := (x : ℝ) + (Q : ℝ) * (x : ℝ) / Real.sqrt V +
    Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U +
    (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)
  let L : ℝ := vaughanFourthScaleLog V x
  let Vlog : ℝ := Real.log (Real.exp 3 * V)
  let Xlog : ℝ := Real.log (4 * (x : ℝ))
  let C : ℝ := vaughanFourthBlockConstant A * B * Real.sqrt L * Vlog * Xlog
  have hxReal : 0 < (x : ℝ) := by exact_mod_cast hx
  have hxOneReal : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hVpos : 0 < V := zero_lt_one.trans_le hV
  have hLnonneg : 0 ≤ L :=
    vaughanFourthScaleLog_nonneg V x
  have hVlogPos : 0 < Vlog := by
    dsimp only [Vlog]
    apply Real.log_pos
    have hExp : 1 < Real.exp (3 : ℝ) := (Real.one_lt_exp_iff).2 (by norm_num)
    nlinarith [mul_pos (Real.exp_pos 3) hVpos]
  have hXlogPos : 0 < Xlog := by
    dsimp only [Xlog]
    exact Real.log_pos (by nlinarith [hxOneReal])
  have hBnonneg : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hConstantNonneg : 0 ≤ vaughanFourthBlockConstant A := by
    unfold vaughanFourthBlockConstant
    positivity [akbaryHambrookBilinearConstant_pos]
  have hCnonneg : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hbridge :=
    sum_weightedPrimitiveVaughanTwistedSumFourEndpointMaximum_le_sum_dyadicBlockMaximum
      (U := U) (V := V) (x := x) (Q := Q) hx hU hV
  have hsum :
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanTwistedSumFourEndpointMaximum U V x q chi.1) ≤
        ∑ _alpha ∈ scales, C := by
    apply hbridge.trans
    apply Finset.sum_le_sum
    intro alpha halpha
    let M : ℕ := 2 ^ alpha
    have hMpos : 0 < M := by positivity
    have hMreal : 0 < (M : ℝ) := by exact_mod_cast hMpos
    rcases Finset.mem_filter.mp halpha with
      ⟨_halphaRange, hMlower, hMupper⟩
    change U / 2 < (M : ℝ) at hMlower
    change (M : ℝ) < (x : ℝ) / V at hMupper
    have hRoot :
        Real.sqrt ((x : ℝ) * (M : ℝ)) ≤
          (x : ℝ) / Real.sqrt V := by
      have hroot' : Real.sqrt ((x : ℝ) * (M : ℝ)) ≤
          Real.sqrt ((x : ℝ) * ((x : ℝ) / V)) := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul_of_nonneg_left hMupper.le hxReal.le
      have heq : Real.sqrt ((x : ℝ) * ((x : ℝ) / V)) =
          (x : ℝ) / Real.sqrt V := by
        rw [Real.sqrt_mul hxReal.le, Real.sqrt_div hxReal.le]
        rw [← mul_div_assoc, Real.mul_self_sqrt hxReal.le]
      rwa [heq] at hroot'
    have hUtwoM : U ≤ 2 * (M : ℝ) := by linarith
    have hsqrtUle : Real.sqrt U ≤ Real.sqrt 2 * Real.sqrt (M : ℝ) := by
      calc
        Real.sqrt U ≤ Real.sqrt (2 * (M : ℝ)) :=
          Real.sqrt_le_sqrt hUtwoM
        _ = Real.sqrt 2 * Real.sqrt (M : ℝ) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqrtUpos : 0 < Real.sqrt U := Real.sqrt_pos.2 hUpos
    have hsqrtMpos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 hMreal
    have hInv : 1 / Real.sqrt (M : ℝ) ≤
        Real.sqrt 2 / Real.sqrt U := by
      apply (div_le_div_iff₀ hsqrtMpos hsqrtUpos).2
      simpa only [one_mul] using hsqrtUle
    have hRootTerm :
        (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) ≤
          (Q : ℝ) * (x : ℝ) / Real.sqrt V := by
      calc
        _ ≤ (Q : ℝ) * ((x : ℝ) / Real.sqrt V) :=
          mul_le_mul_of_nonneg_left hRoot (Nat.cast_nonneg Q)
        _ = _ := by ring
    have hInvTerm :
        (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) ≤
          Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U := by
      calc
        _ = ((Q : ℝ) * (x : ℝ)) * (1 / Real.sqrt (M : ℝ)) := by ring
        _ ≤ ((Q : ℝ) * (x : ℝ)) *
            (Real.sqrt 2 / Real.sqrt U) :=
          mul_le_mul_of_nonneg_left hInv (by positivity)
        _ = _ := by ring
    have hBlockLe :
        (x : ℝ) +
            (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
            (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
            (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) ≤ B := by
      dsimp only [B]
      linarith
    have hLog : Real.log (2 * (M : ℝ)) ≤ L := by
      have hArg : 2 * (M : ℝ) ≤ 2 * (x : ℝ) / V := by
        calc
          2 * (M : ℝ) ≤ 2 * ((x : ℝ) / V) :=
            mul_le_mul_of_nonneg_left hMupper.le (by norm_num)
          _ = 2 * (x : ℝ) / V := by ring
      have hRaw := Real.log_le_log (by positivity) hArg
      dsimp only [L, vaughanFourthScaleLog]
      exact hRaw.trans (le_max_right _ _)
    have hSqrtLog : Real.sqrt (Real.log (2 * (M : ℝ))) ≤
        Real.sqrt L := Real.sqrt_le_sqrt hLog
    have hBlockNonneg : 0 ≤
        (x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
          (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) := by positivity
    have hBlock :=
      sum_weighted_vaughanFourthDyadicBlockMaximum_le_of_psi
        (A := A) (U := U) (V := V) (x := x) (Q := Q) (alpha := alpha)
        hA hpsi hx hU hV halpha
    apply hBlock.trans
    dsimp only [C]
    calc
      vaughanFourthBlockConstant A *
          ((x : ℝ) +
            (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
            (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
            (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
          Real.sqrt (Real.log (2 * (M : ℝ))) * Vlog * Xlog ≤
          vaughanFourthBlockConstant A * B *
            Real.sqrt (Real.log (2 * (M : ℝ))) * Vlog * Xlog := by
        gcongr
      _ ≤ vaughanFourthBlockConstant A * B * Real.sqrt L * Vlog * Xlog := by
        gcongr
  have hcard := card_vaughanFourthDyadicExponents_le_scaleLog
    (U := U) hV x
  change ((scales.card : ℕ) : ℝ) ≤ L / Real.log 2 at hcard
  calc
    _ ≤ ∑ _alpha ∈ scales, C := hsum
    _ = (scales.card : ℝ) * C := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L / Real.log 2) * C :=
      mul_le_mul_of_nonneg_right hcard hCnonneg
    _ = vaughanFourthBlockConstant A / Real.log 2 * B *
        (L * Real.sqrt L) * Vlog * Xlog := by ring
    _ = _ := by rfl

theorem sum_weighted_vaughanThirdLargeDyadicBlockMaximum_le
    {U V : ℝ} {x Q alpha : ℕ}
    (_hx : 1 ≤ x) (_hU : 1 ≤ U) (_hV : 1 ≤ V)
    (halpha : alpha ∈ vaughanThirdLargeDyadicExponents U V x) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanThirdLargeDyadicBlockMaximum U V x q alpha chi) ≤
      akbaryHambrookBilinearConstant *
        ((x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (2 ^ alpha : ℕ)) +
          (Q : ℝ) * (x : ℝ) /
            Real.sqrt ((2 ^ alpha : ℕ) : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
        Real.log (2 * ((2 ^ alpha : ℕ) : ℝ)) *
        Real.log (4 * (x : ℝ)) := by
  classical
  let M : ℕ := 2 ^ alpha
  let R : ℕ := x / M
  have hM : 0 < M := by positivity
  have hMlt : M < x := by
    rcases Finset.mem_filter.mp halpha with ⟨_halphaRange, halphaBounds⟩
    dsimp only [M] at halphaBounds
    exact halphaBounds.2.2
  have hR : 0 < R := Nat.div_pos hMlt.le hM
  have hsm : vaughanThirdLargeDyadicIndices U V x alpha ⊆
      Finset.Ioc M (M + M) := by
    intro t ht
    have htBlock := (Finset.mem_inter.mp ht).2
    rw [dyadicBlock, Finset.mem_Ioc] at htBlock
    rw [Finset.mem_Ioc]
    constructor
    · simpa only [M] using htBlock.1
    · calc
        t ≤ 2 ^ (alpha + 1) := htBlock.2
        _ = M + M := by
          rw [pow_succ]
          dsimp only [M]
          omega
  have hsn : vaughanThirdLargeDyadicRIndices x alpha ⊆
      Finset.Ioc 0 (0 + R) := by
    intro r hr
    rw [vaughanThirdLargeDyadicRIndices, Finset.mem_Icc] at hr
    rw [Finset.mem_Ioc]
    constructor
    · omega
    · simpa only [R, M, zero_add] using hr.2
  have hblock :=
    sum_weighted_bilinearProductCutoffMaximum_subset_Ioc_le_akbaryHambrookBilinearConstant
      Q M M 0 R hM hR
      (vaughanThirdLargeDyadicIndices U V x alpha)
      (vaughanThirdLargeDyadicRIndices x alpha)
      hsm hsn
      (fun t ↦ ((vaughanThirdCoefficient U V t : ℝ) : ℂ))
      (fun _ ↦ (1 : ℂ))
  have hcardR : (vaughanThirdLargeDyadicRIndices x alpha).card = R := by
    rw [vaughanThirdLargeDyadicRIndices, Nat.card_Icc]
    simp [R, M]
  have hraw :
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanThirdLargeDyadicBlockMaximum U V x q alpha chi) ≤
        akbaryHambrookBilinearConstant *
          Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
          Real.sqrt ((R : ℝ) + (Q : ℝ) ^ 2) *
          Real.sqrt (∑ t ∈ vaughanThirdLargeDyadicIndices U V x alpha,
            ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ)‖ ^ 2) *
          Real.sqrt (R : ℝ) *
          Real.log (2 * (((M + M) * R : ℕ) : ℝ)) := by
    simpa only [vaughanThirdLargeDyadicBlockMaximum, M, R, zero_add,
      norm_one, one_pow, Finset.sum_const, hcardR, Nat.cast_id,
      nsmul_eq_mul, mul_one] using hblock
  have henergy :=
    sqrt_sum_norm_sq_vaughanThirdCoefficient_dyadic_le U V x alpha
  have henergy' :
      Real.sqrt (∑ t ∈ vaughanThirdLargeDyadicIndices U V x alpha,
        ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ)‖ ^ 2) ≤
        Real.sqrt (M : ℝ) * Real.log (2 * (M : ℝ)) := by
    simpa only [M] using henergy
  have hMRNat : M * R ≤ x := by
    simpa only [R, Nat.mul_comm] using Nat.div_mul_le_self x M
  have hMR : (M : ℝ) * (R : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast hMRNat
  have hcap :
      2 * ((((M + M) * R : ℕ) : ℝ)) ≤ 4 * (x : ℝ) := by
    norm_num only [Nat.cast_mul, Nat.cast_add]
    nlinarith
  have hlogCap :
      Real.log (2 * ((((M + M) * R : ℕ) : ℝ))) ≤
        Real.log (4 * (x : ℝ)) := by
    exact Real.log_le_log (by positivity) hcap
  have hRle : (R : ℝ) ≤ (x : ℝ) / (M : ℝ) := by
    simpa only [R] using
      (Nat.cast_div_le (α := ℝ) (m := x) (n := M))
  have hsqrtR : Real.sqrt (R : ℝ) ≤
      Real.sqrt ((x : ℝ) / (M : ℝ)) := Real.sqrt_le_sqrt hRle
  have hsqrtAddM :
      Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) ≤
        Real.sqrt (M : ℝ) + (Q : ℝ) := by
    simpa only [← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg Q)] using
      Real.rpow_add_le_add_rpow (Nat.cast_nonneg M) (sq_nonneg (Q : ℝ))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsqrtAddR :
      Real.sqrt ((R : ℝ) + (Q : ℝ) ^ 2) ≤
        Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ) := by
    refine le_trans ?_ (_root_.add_le_add hsqrtR le_rfl)
    simpa only [← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg Q)] using
      Real.rpow_add_le_add_rpow (Nat.cast_nonneg R) (sq_nonneg (Q : ℝ))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hlogM : 0 ≤ Real.log (2 * (M : ℝ)) :=
    Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ 2 * M by omega))
  have hlogX : 0 ≤ Real.log (4 * (x : ℝ)) :=
    Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ 4 * x by omega))
  have hlogK : 0 ≤
      Real.log (2 * ((((M + M) * R : ℕ) : ℝ))) :=
    Real.log_nonneg (by
      have hKpos : 0 < (M + M) * R := Nat.mul_pos (by omega) hR
      exact_mod_cast (show 1 ≤ 2 * ((M + M) * R) by omega))
  have hstage :
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanThirdLargeDyadicBlockMaximum U V x q alpha chi) ≤
        akbaryHambrookBilinearConstant *
          (Real.sqrt (M : ℝ) + (Q : ℝ)) *
          (Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ)) *
          Real.sqrt (M : ℝ) *
          Real.sqrt ((x : ℝ) / (M : ℝ)) *
          Real.log (2 * (M : ℝ)) * Real.log (4 * (x : ℝ)) := by
    calc
      _ ≤ akbaryHambrookBilinearConstant *
          Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
          Real.sqrt ((R : ℝ) + (Q : ℝ) ^ 2) *
          (Real.sqrt (M : ℝ) * Real.log (2 * (M : ℝ))) *
          Real.sqrt (R : ℝ) *
          Real.log (2 * ((((M + M) * R : ℕ) : ℝ))) := by
        exact hraw.trans (by
          gcongr
          positivity [akbaryHambrookBilinearConstant_pos])
      _ ≤ akbaryHambrookBilinearConstant *
          (Real.sqrt (M : ℝ) + (Q : ℝ)) *
          (Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ)) *
          (Real.sqrt (M : ℝ) * Real.log (2 * (M : ℝ))) *
          Real.sqrt ((x : ℝ) / (M : ℝ)) *
          Real.log (4 * (x : ℝ)) := by
        gcongr <;> positivity [akbaryHambrookBilinearConstant_pos]
      _ = akbaryHambrookBilinearConstant *
          (Real.sqrt (M : ℝ) + (Q : ℝ)) *
          (Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ)) *
          Real.sqrt (M : ℝ) *
          Real.sqrt ((x : ℝ) / (M : ℝ)) *
          Real.log (2 * (M : ℝ)) * Real.log (4 * (x : ℝ)) := by ring
  have hmReal : 0 < (M : ℝ) := by exact_mod_cast hM
  have hscalar :
      (Real.sqrt (M : ℝ) + (Q : ℝ)) *
          (Real.sqrt ((x : ℝ) / (M : ℝ)) + (Q : ℝ)) *
          Real.sqrt (M : ℝ) * Real.sqrt ((x : ℝ) / (M : ℝ)) =
        (x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
          (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) := by
    rw [Real.sqrt_div (Nat.cast_nonneg x), Real.sqrt_mul (Nat.cast_nonneg x)]
    field_simp [Real.sqrt_ne_zero'.2 hmReal]
    ring_nf
    rw [Real.sq_sqrt (Nat.cast_nonneg x)]
  calc
    _ ≤ akbaryHambrookBilinearConstant *
        ((x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
          (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
        Real.log (2 * (M : ℝ)) * Real.log (4 * (x : ℝ)) := by
      rw [← hscalar]
      simpa only [mul_assoc] using hstage
    _ = _ := by rfl

theorem sum_weightedPrimitiveVaughanTwistedSumThreeLargeEndpointMaximum_le_sum_dyadicBlockMaximum
    {U V : ℝ} {x Q : ℕ}
    (hx : 1 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanTwistedSumThreeLargeEndpointMaximum U V x q chi.1) ≤
      ∑ alpha ∈ vaughanThirdLargeDyadicExponents U V x,
        ∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : primitiveCharacters q,
              vaughanThirdLargeDyadicBlockMaximum U V x q alpha chi.1 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun chi _ ↦
    vaughanTwistedSumThreeLargeEndpointMaximum_le_sum_dyadicBlockMaximum
      hU hV hx chi.1) (by positivity)

theorem sum_weightedPrimitiveVaughanTwistedSumThreeLargeEndpointMaximum_le
    {U V : ℝ} {x Q : ℕ}
    (hx : 1 ≤ x) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanTwistedSumThreeLargeEndpointMaximum U V x q chi.1) ≤
      akbaryHambrookBilinearConstant / Real.log 2 *
        ((x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * U * V) +
          Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
        (Real.log (2 * U * V)) ^ 2 * Real.log (4 * (x : ℝ)) := by
  classical
  let scales := vaughanThirdLargeDyadicExponents U V x
  let A : ℝ := (x : ℝ) +
    (Q : ℝ) * Real.sqrt ((x : ℝ) * U * V) +
    Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U +
    (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)
  let L : ℝ := Real.log (2 * U * V)
  let Xlog : ℝ := Real.log (4 * (x : ℝ))
  let C : ℝ := akbaryHambrookBilinearConstant * A * L * Xlog
  have hxReal : 0 < (x : ℝ) := by exact_mod_cast hx
  have hxOne : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hVpos : 0 < V := zero_lt_one.trans_le hV
  have hLpos : 0 < L := by
    dsimp only [L]
    apply Real.log_pos
    nlinarith [mul_pos hUpos hVpos]
  have hXlogPos : 0 < Xlog := by
    dsimp only [Xlog]
    exact Real.log_pos (by nlinarith)
  have hAnonneg : 0 ≤ A := by
    dsimp only [A]
    positivity
  have hCnonneg : 0 ≤ C := by
    dsimp only [C]
    positivity [akbaryHambrookBilinearConstant_pos]
  have hbridge :=
    sum_weightedPrimitiveVaughanTwistedSumThreeLargeEndpointMaximum_le_sum_dyadicBlockMaximum
      (U := U) (V := V) (x := x) (Q := Q) hx hU hV
  have hsum :
      (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanTwistedSumThreeLargeEndpointMaximum U V x q chi.1) ≤
        ∑ _alpha ∈ scales, C := by
    apply hbridge.trans
    apply Finset.sum_le_sum
    intro alpha halpha
    let M : ℕ := 2 ^ alpha
    have hMpos : 0 < M := by positivity
    have hmReal : 0 < (M : ℝ) := by exact_mod_cast hMpos
    rcases Finset.mem_filter.mp halpha with
      ⟨_halphaRange, hMlower, hMupper, _hMx⟩
    change U / 2 < (M : ℝ) at hMlower
    change (M : ℝ) ≤ U * V at hMupper
    have hroot :
        Real.sqrt ((x : ℝ) * (M : ℝ)) ≤
          Real.sqrt ((x : ℝ) * U * V) := by
      apply Real.sqrt_le_sqrt
      calc
        (x : ℝ) * (M : ℝ) ≤ (x : ℝ) * (U * V) :=
          mul_le_mul_of_nonneg_left hMupper hxReal.le
        _ = (x : ℝ) * U * V := by ring
    have hUtwoM : U ≤ 2 * (M : ℝ) := by linarith
    have hsqrtUle : Real.sqrt U ≤ Real.sqrt 2 * Real.sqrt (M : ℝ) := by
      calc
        Real.sqrt U ≤ Real.sqrt (2 * (M : ℝ)) :=
          Real.sqrt_le_sqrt hUtwoM
        _ = Real.sqrt 2 * Real.sqrt (M : ℝ) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqrtUpos : 0 < Real.sqrt U := Real.sqrt_pos.2 hUpos
    have hsqrtMpos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 hmReal
    have hinv : 1 / Real.sqrt (M : ℝ) ≤
        Real.sqrt 2 / Real.sqrt U := by
      apply (div_le_div_iff₀ hsqrtMpos hsqrtUpos).2
      simpa only [one_mul] using hsqrtUle
    have hrootTerm :
        (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) ≤
          (Q : ℝ) * Real.sqrt ((x : ℝ) * U * V) :=
      mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg Q)
    have hinvTerm :
        (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) ≤
          Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U := by
      calc
        (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) =
            ((Q : ℝ) * (x : ℝ)) *
              (1 / Real.sqrt (M : ℝ)) := by ring
        _ ≤ ((Q : ℝ) * (x : ℝ)) *
            (Real.sqrt 2 / Real.sqrt U) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U := by ring
    have hAblock :
        (x : ℝ) +
            (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
            (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
            (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) ≤ A := by
      dsimp only [A]
      linarith
    have hlog : Real.log (2 * (M : ℝ)) ≤ L := by
      dsimp only [L]
      apply Real.log_le_log (by positivity)
      nlinarith
    have hAblockNonneg : 0 ≤
        (x : ℝ) +
          (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
          (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
          (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ) := by positivity
    have hlogMNonneg : 0 ≤ Real.log (2 * (M : ℝ)) :=
      Real.log_nonneg (by
        exact_mod_cast (show 1 ≤ 2 * M by omega))
    calc
      _ ≤ akbaryHambrookBilinearConstant *
          ((x : ℝ) +
            (Q : ℝ) * Real.sqrt ((x : ℝ) * (M : ℝ)) +
            (Q : ℝ) * (x : ℝ) / Real.sqrt (M : ℝ) +
            (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
          Real.log (2 * (M : ℝ)) * Xlog := by
        simpa only [scales, M, Xlog] using
          (sum_weighted_vaughanThirdLargeDyadicBlockMaximum_le
            (U := U) (V := V) (x := x) (Q := Q) (alpha := alpha)
            hx hU hV halpha)
      _ ≤ C := by
        dsimp only [C]
        calc
          _ ≤ akbaryHambrookBilinearConstant * A * Real.log (2 * (M : ℝ)) * Xlog := by
            apply mul_le_mul_of_nonneg_right _ hXlogPos.le
            apply mul_le_mul_of_nonneg_right _ hlogMNonneg
            exact mul_le_mul_of_nonneg_left hAblock
              akbaryHambrookBilinearConstant_pos.le
          _ ≤ akbaryHambrookBilinearConstant * A * L * Xlog := by
            apply mul_le_mul_of_nonneg_right _ hXlogPos.le
            exact mul_le_mul_of_nonneg_left hlog
              (mul_nonneg akbaryHambrookBilinearConstant_pos.le hAnonneg)
  have hcard := card_vaughanThirdLargeDyadicExponents_le_log hU hV x
  change ((scales.card : ℕ) : ℝ) ≤ L / Real.log 2 at hcard
  calc
    _ ≤ ∑ _alpha ∈ scales, C := hsum
    _ = (scales.card : ℝ) * C := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L / Real.log 2) * C :=
      mul_le_mul_of_nonneg_right hcard hCnonneg
    _ = akbaryHambrookBilinearConstant / Real.log 2 * A * L ^ 2 * Xlog := by ring
    _ = _ := by rfl

theorem primitiveRawMeanValueCumulative_nat_eq_weightedRawEndpointMaximum
    (x Q : ℕ) :
    primitiveRawMeanValueCumulative x Q =
      ∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            primitiveRawEndpointMaximum x q chi := by
  rw [primitiveRawMeanValueCumulative_nat]
  change (∑ q ∈ Finset.Icc 0 Q, primitiveRawMeanValueWeight x q) =
    ∑ q ∈ Finset.Ioc 0 Q, primitiveRawMeanValueWeight x q
  symm
  apply Finset.sum_subset
  · intro q hq
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le q, (Finset.mem_Ioc.mp hq).2⟩
  · intro q hqIcc hqNotIoc
    have hqZero : q = 0 := by
      rcases Finset.mem_Icc.mp hqIcc with ⟨_hqNonneg, hqQ⟩
      by_contra hqNe
      exact hqNotIoc (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hqNe, hqQ⟩)
    subst q
    exact primitiveRawMeanValueWeight_zero x

theorem primitiveRawMeanValueCumulative_nat_le_psi_mul_sq
    (x Q : ℕ) :
    primitiveRawMeanValueCumulative x Q ≤
      Chebyshev.psi x * (Q : ℝ) ^ 2 := by
  rw [primitiveRawMeanValueCumulative_nat_eq_weightedRawEndpointMaximum]
  have hpsi : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            primitiveRawEndpointMaximum x q chi) ≤
        ∑ q ∈ Finset.Ioc 0 Q, (q : ℝ) * Chebyshev.psi x := by
      apply Finset.sum_le_sum
      intro q hq
      have hqpos : 0 < q := (Finset.mem_Ioc.mp hq).1
      have hphi : 0 < (q.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hqpos
      have hmass :
          (∑ chi : primitiveCharacters q,
              primitiveRawEndpointMaximum x q chi) ≤
            (q.totient : ℝ) * Chebyshev.psi x := by
        calc
          (∑ chi : primitiveCharacters q,
              primitiveRawEndpointMaximum x q chi) ≤
              ∑ _chi : primitiveCharacters q, Chebyshev.psi x := by
            apply Finset.sum_le_sum
            intro chi _hchi
            exact primitiveRawEndpointMaximum_le_psi x q chi
          _ = (Fintype.card (primitiveCharacters q) : ℝ) *
              Chebyshev.psi x := by simp
          _ ≤ (q.totient : ℝ) * Chebyshev.psi x := by
            apply mul_le_mul_of_nonneg_right _ hpsi
            exact_mod_cast card_primitiveCharacters_le_totient hqpos
      calc
        (q : ℝ) / (q.totient : ℝ) *
            (∑ chi : primitiveCharacters q,
              primitiveRawEndpointMaximum x q chi) ≤
            (q : ℝ) / (q.totient : ℝ) *
              ((q.totient : ℝ) * Chebyshev.psi x) := by
          exact mul_le_mul_of_nonneg_left hmass (by positivity)
        _ = (q : ℝ) * Chebyshev.psi x := by field_simp
    _ ≤ ∑ _q ∈ Finset.Ioc 0 Q,
        (Q : ℝ) * Chebyshev.psi x := by
      apply Finset.sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_right _ hpsi
      exact_mod_cast (Finset.mem_Ioc.mp hq).2
    _ = Chebyshev.psi x * (Q : ℝ) ^ 2 := by
      simp [Nat.card_Ioc]
      ring

noncomputable def vaughanPrimitiveMeanMajorant
    (A U V : ℝ) (x Q : ℕ) : ℝ :=
  A * U * (Q : ℝ) ^ 2 +
    ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V) *
      (Real.log ((x : ℝ) * V)) ^ 2 +
    ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U) *
      (Real.log ((x : ℝ) * U)) ^ 2 +
    akbaryHambrookBilinearConstant / Real.log 2 *
      ((x : ℝ) + (Q : ℝ) * Real.sqrt ((x : ℝ) * U * V) +
        Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U +
        (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
      (Real.log (2 * U * V)) ^ 2 * Real.log (4 * (x : ℝ)) +
    vaughanFourthBlockConstant A / Real.log 2 *
      ((x : ℝ) + (Q : ℝ) * (x : ℝ) / Real.sqrt V +
        Real.sqrt 2 * (Q : ℝ) * (x : ℝ) / Real.sqrt U +
        (Q : ℝ) ^ 2 * Real.sqrt (x : ℝ)) *
      (vaughanFourthScaleLog V x * Real.sqrt (vaughanFourthScaleLog V x)) *
      Real.log (Real.exp 3 * V) * Real.log (4 * (x : ℝ))

end PrimeGap186
