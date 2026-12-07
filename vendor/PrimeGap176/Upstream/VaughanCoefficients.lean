/-
Adapted from OpenAI, PrimeGaps186 (Apache-2.0), commit 61340d0.
See LICENSE-Apache-2.0.txt and NOTICE-PrimeGaps186.md.
Ported selected declarations to Mathlib v4.32.1.
-/
import PrimeGap176.Upstream.OrdinaryConductorAssembly
import PrimeGap176.Upstream.OrdinaryConductorCommon
import PrimeGap176.Upstream.PrimitiveLargeSieve

/-! Dyadic coefficient bounds and the squarefree divisor estimates for Vaughan’s identity. -/

noncomputable section

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric

noncomputable def arithmeticFunctionLowCutoff
    (U : ℝ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if (n : ℝ) ≤ U then f n else 0, by simp⟩

noncomputable def arithmeticFunctionHighCutoff
    (U : ℝ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  f - arithmeticFunctionLowCutoff U f

theorem arithmeticFunctionLowCutoff_apply_of_le
    {U : ℝ} {f : ArithmeticFunction ℝ} {n : ℕ}
    (hn : (n : ℝ) ≤ U) :
    arithmeticFunctionLowCutoff U f n = f n := by
  simp [arithmeticFunctionLowCutoff, hn]

theorem arithmeticFunctionHighCutoff_apply_of_le
    {U : ℝ} {f : ArithmeticFunction ℝ} {n : ℕ}
    (hn : (n : ℝ) ≤ U) :
    arithmeticFunctionHighCutoff U f n = 0 := by
  change f n - arithmeticFunctionLowCutoff U f n = 0
  rw [arithmeticFunctionLowCutoff_apply_of_le hn, sub_self]

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff

def dyadicBlock (alpha : ℕ) : Finset ℕ :=
  Finset.Ioc (2 ^ alpha) (2 ^ (alpha + 1))

def dyadicExponentRange (X : ℕ) : Finset ℕ :=
  Finset.range (Nat.log 2 X + 1)

theorem mem_dyadicBlock_iff_log_pred_eq
    {t alpha : ℕ} (ht : 2 ≤ t) :
    t ∈ dyadicBlock alpha ↔ Nat.log 2 (t - 1) = alpha := by
  rw [dyadicBlock, Finset.mem_Ioc]
  constructor
  · intro hblock
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · omega
  · intro hlog
    have htPred : t - 1 ≠ 0 := by omega
    have hlower := Nat.pow_log_le_self 2 htPred
    have hupper := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (t - 1)
    rw [hlog] at hlower hupper
    constructor
    · omega
    · simpa only [Nat.succ_eq_add_one] using (show t ≤ 2 ^ alpha.succ by omega)

theorem sum_eq_sum_dyadicBlocks
    {A : Type*} [AddCommMonoid A] {X : ℕ}
    (s : Finset ℕ) (hs : ∀ t ∈ s, 2 ≤ t ∧ t ≤ X)
    (f : ℕ → A) :
    (∑ t ∈ s, f t) =
      ∑ alpha ∈ dyadicExponentRange X,
        ∑ t ∈ s.filter (fun t ↦ t ∈ dyadicBlock alpha), f t := by
  let exponent : ℕ → ℕ := fun t ↦ Nat.log 2 (t - 1)
  have hmaps : ∀ t ∈ s, exponent t ∈ dyadicExponentRange X := by
    intro t ht
    rw [dyadicExponentRange, Finset.mem_range]
    have htX := (hs t ht).2
    have hlog : Nat.log 2 (t - 1) ≤ Nat.log 2 X :=
      Nat.log_mono_right (by omega)
    exact Nat.lt_succ_of_le hlog
  have hfiber (alpha : ℕ) :
      s.filter (fun t ↦ t ∈ dyadicBlock alpha) =
        s.filter (fun t ↦ exponent t = alpha) := by
    ext t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ht, hblock⟩
      exact ⟨ht, (mem_dyadicBlock_iff_log_pred_eq (hs t ht).1).mp hblock⟩
    · rintro ⟨ht, hlog⟩
      exact ⟨ht, (mem_dyadicBlock_iff_log_pred_eq (hs t ht).1).mpr hlog⟩
  symm
  calc
    (∑ alpha ∈ dyadicExponentRange X,
        ∑ t ∈ s.filter (fun t ↦ t ∈ dyadicBlock alpha), f t) =
        ∑ alpha ∈ dyadicExponentRange X,
          ∑ t ∈ s.filter (fun t ↦ exponent t = alpha), f t := by
      apply Finset.sum_congr rfl
      intro alpha _halpha
      rw [hfiber]
    _ = ∑ t ∈ s, f t :=
      Finset.sum_fiberwise_of_maps_to hmaps f

theorem card_dyadicExponentRange_le_log
    {X : ℕ} (hX : 0 < X) :
    ((dyadicExponentRange X).card : ℝ) ≤
      Real.log (2 * (X : ℝ)) / Real.log 2 := by
  have hpowNat : 2 ^ (Nat.log 2 X + 1) ≤ 2 * X := by
    calc
      2 ^ (Nat.log 2 X + 1) = 2 ^ Nat.log 2 X * 2 := by rw [pow_succ]
      _ ≤ X * 2 := Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 hX.ne')
      _ = 2 * X := Nat.mul_comm X 2
  have hpowReal :
      (2 : ℝ) ^ (Nat.log 2 X + 1) ≤ 2 * (X : ℝ) := by
    exact_mod_cast hpowNat
  have hlog := Real.log_le_log
    (pow_pos (by norm_num : (0 : ℝ) < 2) (Nat.log 2 X + 1)) hpowReal
  rw [Real.log_pow] at hlog
  rw [dyadicExponentRange, Finset.card_range]
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 hlog

noncomputable def vaughanFourthCoefficient (V : ℝ) (k : ℕ) : ℝ :=
  ∑ d ∈ k.divisors.filter (fun d : ℕ => (d : ℝ) ≤ V),
    ((ArithmeticFunction.moebius d : ℤ) : ℝ)

theorem sum_moebius_divisors_gcd
    {m P : ℕ} :
    (∑ d ∈ (m.gcd P).divisors,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
      if Nat.Coprime m P then 1 else 0 := by
  change (∑ d ∈ (m.gcd P).divisors,
    (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d) = _
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.coe_moebius_mul_coe_zeta]
  by_cases h : Nat.Coprime m P <;> simp [h]

theorem abs_sum_moebius_div_coprime_le_one (D N : ℕ) :
    |∑ n ∈ (Finset.Ioc 0 N).filter (fun n => Nat.Coprime n D),
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ 1 := by
  classical
  by_cases hN : N = 0
  · subst N
    simp
  have hNPos : 0 < N := Nat.pos_of_ne_zero hN
  let S : Finset ℕ :=
    (Finset.Ioc 0 N).filter (fun n => Nat.Coprime n D)
  let P : ℕ := ∏ n ∈ S, n
  let A : Finset ℕ :=
    (Finset.Ioc 0 N).filter (fun m => Nat.Coprime m P)
  have hPCoprime : Nat.Coprime P D := by
    dsimp [P]
    apply Nat.Coprime.prod_left
    intro n hn
    exact (Finset.mem_filter.mp hn).2
  have hRestrictedDivisors (m : ℕ) (hm : m ∈ Finset.Ioc 0 N) :
      (m.gcd P).divisors =
        m.divisors.filter (fun n => Nat.Coprime n D) := by
    have hmPos : 0 < m := (Finset.mem_Ioc.mp hm).1
    have hGcdPos : 0 < m.gcd P := Nat.gcd_pos_of_pos_left P hmPos
    ext n
    simp only [Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨hnGcd, -⟩
      have hnm : n ∣ m := hnGcd.trans (Nat.gcd_dvd_left m P)
      have hnP : n ∣ P := hnGcd.trans (Nat.gcd_dvd_right m P)
      exact ⟨⟨hnm, hmPos.ne'⟩, Nat.Coprime.of_dvd_left hnP hPCoprime⟩
    · rintro ⟨⟨hnm, -⟩, hnCoprime⟩
      have hnPos : 0 < n := Nat.pos_of_dvd_of_pos hnm hmPos
      have hnLeN : n ≤ N :=
        (Nat.le_of_dvd hmPos hnm).trans (Finset.mem_Ioc.mp hm).2
      have hnS : n ∈ S :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hnPos, hnLeN⟩, hnCoprime⟩
      have hnP : n ∣ P := by
        dsimp [P]
        exact Finset.dvd_prod_of_mem (fun k : ℕ => k) hnS
      exact ⟨Nat.dvd_gcd hnm hnP, hGcdPos.ne'⟩
  have hRangeDivisors (m : ℕ) (hm : m ∈ Finset.Ioc 0 N) :
      S.filter (fun n => n ∣ m) =
        m.divisors.filter (fun n => Nat.Coprime n D) := by
    have hmPos : 0 < m := (Finset.mem_Ioc.mp hm).1
    ext n
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hnS, hnm⟩
      exact ⟨⟨hnm, hmPos.ne'⟩, (Finset.mem_filter.mp hnS).2⟩
    · rintro ⟨⟨hnm, -⟩, hnCoprime⟩
      have hnPos : 0 < n := Nat.pos_of_dvd_of_pos hnm hmPos
      have hnLeN : n ≤ N :=
        (Nat.le_of_dvd hmPos hnm).trans (Finset.mem_Ioc.mp hm).2
      exact ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hnPos, hnLeN⟩, hnCoprime⟩, hnm⟩
  have hIndicator (m : ℕ) (hm : m ∈ Finset.Ioc 0 N) :
      (∑ n ∈ S, if n ∣ m then
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0) =
        if Nat.Coprime m P then 1 else 0 := by
    rw [← Finset.sum_filter, hRangeDivisors m hm, ← hRestrictedDivisors m hm]
    exact sum_moebius_divisors_gcd
  have hCardA :
      (A.card : ℝ) =
        ∑ n ∈ S, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
          ((N / n : ℕ) : ℝ) := by
    calc
      (A.card : ℝ) =
          ∑ m ∈ Finset.Ioc 0 N,
            if Nat.Coprime m P then (1 : ℝ) else 0 := by
        simp [A]
      _ = ∑ m ∈ Finset.Ioc 0 N, ∑ n ∈ S,
            if n ∣ m then
              ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro m hm
        exact (hIndicator m hm).symm
      _ = ∑ n ∈ S, ∑ m ∈ Finset.Ioc 0 N,
            if n ∣ m then
              ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ n ∈ S, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
            ((N / n : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          Nat.Ioc_filter_dvd_card_eq_div]
        ring
  have hDecomposition :
      (N : ℝ) * (∑ n ∈ S,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) =
        (A.card : ℝ) +
          ∑ n ∈ S, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
            (((N % n : ℕ) : ℝ) / (n : ℝ)) := by
    rw [hCardA, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnReal : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1.ne'
    conv_lhs => rw [← Nat.div_add_mod N n]
    push_cast
    field_simp
  have hEraseSum :
      (∑ n ∈ S, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
          (((N % n : ℕ) : ℝ) / (n : ℝ))) =
        ∑ n ∈ S.erase 1, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
          (((N % n : ℕ) : ℝ) / (n : ℝ)) := by
    by_cases hOne : 1 ∈ S
    · rw [← Finset.sum_erase_add _ _ hOne]
      simp [Nat.mod_one]
    · rw [Finset.erase_eq_of_notMem hOne]
  have hRemainder :
      |∑ n ∈ S, ((ArithmeticFunction.moebius n : ℤ) : ℝ) *
          (((N % n : ℕ) : ℝ) / (n : ℝ))| ≤
        ((S.erase 1).card : ℝ) := by
    rw [hEraseSum]
    calc
      _ ≤ ∑ _n ∈ S.erase 1, (1 : ℝ) := by
        rw [← Real.norm_eq_abs]
        apply norm_sum_le_of_le
        intro n hn
        have hnPos : 0 < n :=
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hn)).1).1
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (show 0 ≤ ((N % n : ℕ) : ℝ) / (n : ℝ) by positivity)]
        exact (mul_le_of_le_one_left (by positivity)
          (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n))).trans
          ((div_le_one (by positivity)).2 (by exact_mod_cast (Nat.mod_lt N hnPos).le))
      _ = _ := by simp
  have hDisjoint : Disjoint A (S.erase 1) := by
    rw [Finset.disjoint_left]
    intro n hnA hnErase
    have hnS : n ∈ S := Finset.mem_of_mem_erase hnErase
    have hnDivP : n ∣ P := by
      dsimp [P]
      exact Finset.dvd_prod_of_mem (fun k : ℕ => k) hnS
    have hnCoprime : Nat.Coprime n P := (Finset.mem_filter.mp hnA).2
    have hnOne : n = 1 :=
      Nat.eq_one_of_dvd_coprimes hnCoprime (dvd_refl n) hnDivP
    exact (Finset.ne_of_mem_erase hnErase) hnOne
  have hASubset : A ⊆ Finset.Ioc 0 N := Finset.filter_subset _ _
  have hEraseSubset : S.erase 1 ⊆ Finset.Ioc 0 N :=
    (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  have hCardNat : A.card + (S.erase 1).card ≤ N := by
    have hUnion := Finset.card_le_card
      (Finset.union_subset hASubset hEraseSubset)
    rw [Finset.card_union_of_disjoint hDisjoint, Nat.card_Ioc] at hUnion
    simpa using hUnion
  have hCard :
      (A.card : ℝ) + ((S.erase 1).card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hCardNat
  have hScaled :
      |(N : ℝ) * (∑ n ∈ S,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ))| ≤ (N : ℝ) := by
    rw [hDecomposition]
    exact ((abs_add_le _ _).trans (add_le_add le_rfl hRemainder)).trans
      (by simpa using hCard)
  have hNReal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNPos
  apply (mul_le_mul_iff_right₀ hNReal).mp
  simpa [S, abs_mul, abs_of_nonneg hNReal.le] using hScaled

def squarefreeCandidateIndices (N : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 N).filter (fun n ↦ ¬4 ∣ n ∧ ¬9 ∣ n)

theorem card_squarefreeCandidateIndices (N : ℕ) :
    (squarefreeCandidateIndices N).card =
      N - N / 4 - N / 9 + N / 36 := by
  let s := Finset.Ioc 0 N
  let a := s.filter (fun n ↦ 4 ∣ n)
  let na := s.filter (fun n ↦ ¬4 ∣ n)
  let b := s.filter (fun n ↦ 9 ∣ n)
  let ab := b.filter (fun n ↦ 4 ∣ n)
  let nab := na.filter (fun n ↦ 9 ∣ n)
  have hs : s.card = N := by
    simp [s, Nat.card_Ioc]
  have ha : a.card = N / 4 := by
    simpa only [a, s] using Nat.Ioc_filter_dvd_card_eq_div N 4
  have hb : b.card = N / 9 := by
    simpa only [b, s] using Nat.Ioc_filter_dvd_card_eq_div N 9
  have habFinset : ab = s.filter (fun n ↦ 36 ∣ n) := by
    ext n
    simp only [ab, b, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hn, h9⟩, h4⟩
      refine ⟨hn, ?_⟩
      simpa only [show 36 = 4 * 9 by norm_num] using
        (by norm_num : Nat.Coprime 4 9).mul_dvd_of_dvd_of_dvd h4 h9
    · rintro ⟨hn, h36⟩
      exact ⟨⟨hn, (by omega : 9 ∣ 36).trans h36⟩,
        (by omega : 4 ∣ 36).trans h36⟩
  have hab : ab.card = N / 36 := by
    rw [habFinset]
    exact Nat.Ioc_filter_dvd_card_eq_div N 36
  have hsplitA : a.card + na.card = s.card := by
    simpa only [a, na] using
      (Finset.card_filter_add_card_filter_not (s := s) (fun n ↦ 4 ∣ n))
  have hsplitB : ab.card + nab.card = b.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := b) (fun n ↦ 4 ∣ n)
    have hnotEq : b.filter (fun n ↦ ¬4 ∣ n) = nab := by
      ext n
      simp only [b, nab, na, Finset.mem_filter]
      tauto
    simpa only [ab, hnotEq] using h
  have hsplitNine : nab.card + (squarefreeCandidateIndices N).card =
      na.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := na) (fun n ↦ 9 ∣ n)
    have hcandEq : na.filter (fun n ↦ ¬9 ∣ n) =
        squarefreeCandidateIndices N := by
      ext n
      simp only [na, squarefreeCandidateIndices, Finset.mem_filter]
      tauto
    simpa only [nab, hcandEq] using h
  omega

theorem sum_sq_moebius_eq_card_squarefree (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N,
      (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2) =
      (((Finset.Ioc 0 N).filter Squarefree).card : ℝ) := by
  calc
    _ = ∑ n ∈ Finset.Ioc 0 N, if Squarefree n then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [← Int.cast_pow, ArithmeticFunction.moebius_sq]
      split_ifs <;> norm_num
    _ = _ := by simp

theorem squarefree_subset_candidateIndices (N : ℕ) :
    (Finset.Ioc 0 N).filter Squarefree ⊆ squarefreeCandidateIndices N := by
  intro n hn
  rcases Finset.mem_filter.mp hn with ⟨hnIoc, hsq⟩
  rw [squarefreeCandidateIndices, Finset.mem_filter]
  refine ⟨hnIoc, ?_, ?_⟩
  · intro h4
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two)
      (by simpa using h4)
  · intro h9
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq 3 Nat.prime_three)
      (by simpa using h9)

theorem sum_sq_moebius_le_two_thirds (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N,
      (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2) ≤
      (2 / 3 : ℝ) * ((N : ℝ) + 2) := by
  rw [sum_sq_moebius_eq_card_squarefree]
  have hcard := Finset.card_le_card (squarefree_subset_candidateIndices N)
  have hcandidates :
      3 * (squarefreeCandidateIndices N).card ≤ 2 * (N + 2) := by
    rw [card_squarefreeCandidateIndices]
    omega
  have hcandidatesReal :
      (3 : ℝ) * ((squarefreeCandidateIndices N).card : ℝ) ≤
        2 * ((N : ℝ) + 2) := by
    exact_mod_cast hcandidates
  have hcardReal :
      (((Finset.Ioc 0 N).filter Squarefree).card : ℝ) ≤
        ((squarefreeCandidateIndices N).card : ℝ) := by
    exact_mod_cast hcard
  nlinarith

def moebiusSquare (n : ℕ) : ℝ :=
  (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2

def moebiusSquarePrefix (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 N, moebiusSquare n

theorem sum_range_moebiusSquare (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), moebiusSquare n) =
      moebiusSquarePrefix N := by
  rw [← Nat.Ico_zero_eq_range, Finset.Ico_add_one_right_eq_Icc,
    Finset.Icc_eq_cons_Ioc (Nat.zero_le N), Finset.sum_cons]
  simp [moebiusSquare, moebiusSquarePrefix]

theorem moebiusSquare_abel (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Ioc 0 N, moebiusSquare n / (n : ℝ)) =
      moebiusSquarePrefix N / (N : ℝ) +
        ∑ n ∈ Finset.Ioc 0 (N - 1), moebiusSquarePrefix n *
          ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
  have h := Finset.sum_Ioc_by_parts (fun n : ℕ ↦ ((n : ℝ))⁻¹)
    moebiusSquare (show 0 < N by omega)
  simp_rw [sum_range_moebiusSquare] at h
  have hprefixZero : moebiusSquarePrefix 0 = 0 := by
    simp [moebiusSquarePrefix]
  rw [hprefixZero] at h
  calc
    _ = ∑ n ∈ Finset.Ioc 0 N, (n : ℝ)⁻¹ * moebiusSquare n := by
      apply Finset.sum_congr rfl
      intro n _hn
      ring
    _ = (N : ℝ)⁻¹ * moebiusSquarePrefix N -
        ∑ n ∈ Finset.Ioc 0 (N - 1),
          (((n + 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) *
            moebiusSquarePrefix n := by
      simpa only [smul_eq_mul, mul_zero, sub_zero] using h
    _ = _ := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro n _hn
        ring

theorem moebiusSquare_abel_weights (N : ℕ) (hN : 1 ≤ N) :
    ((N : ℝ) + 2) / (N : ℝ) +
        ∑ n ∈ Finset.Ioc 0 (N - 1), ((n : ℝ) + 2) *
          ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) =
      (harmonic N : ℝ) + 2 := by
  rcases Nat.exists_eq_add_of_le hN with ⟨k, rfl⟩
  induction k with
  | zero => norm_num [harmonic]
  | succ k ih =>
      have ih' := ih (by omega : 1 ≤ 1 + k)
      simp only [show 1 + k - 1 = k by omega] at ih'
      rw [show 1 + (k + 1) - 1 = k + 1 by omega,
        Finset.sum_Ioc_succ_top (Nat.zero_le k),
        show 1 + (k + 1) = (1 + k) + 1 by omega, harmonic_succ]
      simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      calc
        _ = (((1 + k : ℕ) : ℝ) + 2) / ((1 + k : ℕ) : ℝ) +
              ∑ n ∈ Finset.Ioc 0 k, ((n : ℝ) + 2) *
                ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) +
              (((1 + k + 1 : ℕ) : ℝ))⁻¹ := by
            norm_num only [Nat.cast_add, Nat.cast_one]
            field_simp
            ring
        _ = ((harmonic (1 + k) : ℝ) + 2) +
              (((1 + k + 1 : ℕ) : ℝ))⁻¹ := by rw [ih']
        _ = _ := by ring

theorem sum_sq_moebius_div_le_two_thirds
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Ioc 0 N,
      (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2 / (n : ℝ)) ≤
      (2 / 3 : ℝ) * (Real.log (N : ℝ) + 3) := by
  change (∑ n ∈ Finset.Ioc 0 N, moebiusSquare n / (n : ℝ)) ≤ _
  rw [moebiusSquare_abel N hN]
  calc
    moebiusSquarePrefix N / (N : ℝ) +
          ∑ n ∈ Finset.Ioc 0 (N - 1), moebiusSquarePrefix n *
            ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) ≤
        (2 / 3 : ℝ) * ((N : ℝ) + 2) / (N : ℝ) +
          ∑ n ∈ Finset.Ioc 0 (N - 1),
            (2 / 3 : ℝ) * ((n : ℝ) + 2) *
              ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_right
          (by simpa [moebiusSquarePrefix, moebiusSquare] using
            sum_sq_moebius_le_two_thirds N)
          (by positivity)
      · apply Finset.sum_le_sum
        intro n hn
        have hnpos : 0 < n := (Finset.mem_Ioc.mp hn).1
        have hweight :
            0 ≤ (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ := by
          apply sub_nonneg.mpr
          exact inv_anti₀ (by exact_mod_cast hnpos) (by norm_num)
        exact mul_le_mul_of_nonneg_right
          (by simpa [moebiusSquarePrefix, moebiusSquare] using
            sum_sq_moebius_le_two_thirds n)
          hweight
    _ = (2 / 3 : ℝ) *
        (((N : ℝ) + 2) / (N : ℝ) +
          ∑ n ∈ Finset.Ioc 0 (N - 1), ((n : ℝ) + 2) *
            ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)) := by
      have hsum :
          (∑ n ∈ Finset.Ioc 0 (N - 1),
            (2 / 3 : ℝ) * ((n : ℝ) + 2) *
              ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)) =
          (2 / 3 : ℝ) *
            ∑ n ∈ Finset.Ioc 0 (N - 1), ((n : ℝ) + 2) *
              ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _hn
        ring
      rw [hsum]
      ring
    _ = (2 / 3 : ℝ) * ((harmonic N : ℝ) + 2) := by
      rw [moebiusSquare_abel_weights N hN]
    _ ≤ (2 / 3 : ℝ) * (Real.log (N : ℝ) + 3) := by
      have hH := harmonic_le_one_add_log N
      norm_num at hH ⊢
      linarith

theorem moebiusSquare_nonneg (n : ℕ) : 0 ≤ moebiusSquare n :=
  sq_nonneg _

noncomputable def moebiusSquareDiv : ArithmeticFunction ℝ :=
  ⟨fun n ↦ moebiusSquare n / (n : ℝ), by simp [moebiusSquare]⟩

theorem moebiusSquareDiv_nonneg (n : ℕ) :
    0 ≤ moebiusSquareDiv n :=
  div_nonneg (moebiusSquare_nonneg n) (Nat.cast_nonneg n)

theorem moebiusSquare_divisorCard_div_le_convolution (n : ℕ) :
    moebiusSquare n * (n.divisors.card : ℝ) / (n : ℝ) ≤
      (moebiusSquareDiv * moebiusSquareDiv) n := by
  rw [ArithmeticFunction.mul_apply]
  rw [show
      (∑ x ∈ n.divisorsAntidiagonal,
        moebiusSquareDiv x.1 * moebiusSquareDiv x.2) =
        ∑ d ∈ n.divisors, moebiusSquareDiv d * moebiusSquareDiv (n / d) from
      Nat.sum_divisorsAntidiagonal
        (fun a b ↦ moebiusSquareDiv a * moebiusSquareDiv b)]
  by_cases hsq : Squarefree n
  · have hgn : moebiusSquare n = 1 := by
      rw [moebiusSquare, ← Int.cast_pow, ArithmeticFunction.moebius_sq,
        if_pos hsq]
      norm_num
    rw [hgn, one_mul]
    have hterm (d : ℕ) (hd : d ∈ n.divisors) :
        moebiusSquareDiv d * moebiusSquareDiv (n / d) =
          1 / (n : ℝ) := by
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hprodNat : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hprod : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast hprodNat
      have hgd : moebiusSquare d = 1 := by
        rw [moebiusSquare, ← Int.cast_pow, ArithmeticFunction.moebius_sq,
          if_pos (hsq.squarefree_of_dvd hdvd)]
        norm_num
      have hgnd : moebiusSquare (n / d) = 1 := by
        rw [moebiusSquare, ← Int.cast_pow, ArithmeticFunction.moebius_sq,
          if_pos (hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hdvd))]
        norm_num
      rw [moebiusSquareDiv, ArithmeticFunction.coe_mk, hgd, hgnd]
      norm_num only [one_div]
      rw [← mul_inv, hprod]
    calc
      (n.divisors.card : ℝ) / (n : ℝ) =
          ∑ _d ∈ n.divisors, 1 / (n : ℝ) := by
        simp [div_eq_mul_inv]
      _ = ∑ d ∈ n.divisors,
          moebiusSquareDiv d * moebiusSquareDiv (n / d) := by
        apply Finset.sum_congr rfl
        intro d hd
        exact (hterm d hd).symm
      _ ≤ _ := le_rfl
  · have hgn : moebiusSquare n = 0 := by
      rw [moebiusSquare, ← Int.cast_pow, ArithmeticFunction.moebius_sq,
        if_neg hsq]
      norm_num
    rw [hgn, zero_mul, zero_div]
    exact Finset.sum_nonneg fun d _hd ↦
      mul_nonneg (moebiusSquareDiv_nonneg d)
        (moebiusSquareDiv_nonneg (n / d))

theorem sum_sq_moebius_mul_card_divisors_div_le_four_ninths
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Ioc 0 N,
      (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2 *
        (n.divisors.card : ℝ) / (n : ℝ)) ≤
      (4 / 9 : ℝ) * (Real.log (N : ℝ) + 3) ^ 2 := by
  let s := Finset.Ioc 0 N
  let box := s ×ˢ s
  let pairs := box.filter (fun x : ℕ × ℕ ↦ x.1 * x.2 ≤ N)
  have hpairsSubset : pairs ⊆ box := Finset.filter_subset _ _
  have hdrop :
      (∑ x ∈ pairs, moebiusSquareDiv x.1 * moebiusSquareDiv x.2) ≤
        ∑ x ∈ box, moebiusSquareDiv x.1 * moebiusSquareDiv x.2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hpairsSubset
    intro x _hx _hnot
    exact mul_nonneg (moebiusSquareDiv_nonneg x.1)
      (moebiusSquareDiv_nonneg x.2)
  have hfirst := sum_sq_moebius_div_le_two_thirds hN
  have hsumNonneg : 0 ≤ ∑ n ∈ s, moebiusSquareDiv n :=
    Finset.sum_nonneg fun n _hn ↦ moebiusSquareDiv_nonneg n
  have hrightNonneg :
      0 ≤ (2 / 3 : ℝ) * (Real.log (N : ℝ) + 3) := by
    have hlog : 0 ≤ Real.log (N : ℝ) := by
      exact Real.log_nonneg (by exact_mod_cast hN)
    positivity
  calc
    (∑ n ∈ Finset.Ioc 0 N,
        (((ArithmeticFunction.moebius n : ℤ) : ℝ)) ^ 2 *
          (n.divisors.card : ℝ) / (n : ℝ)) ≤
        ∑ n ∈ Finset.Ioc 0 N,
          (moebiusSquareDiv * moebiusSquareDiv) n := by
      apply Finset.sum_le_sum
      intro n _hn
      simpa only [moebiusSquare] using
        moebiusSquare_divisorCard_div_le_convolution n
    _ = ∑ x ∈ pairs,
        moebiusSquareDiv x.1 * moebiusSquareDiv x.2 := by
      simpa only [s, box, pairs] using
        ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter
          moebiusSquareDiv moebiusSquareDiv N
    _ ≤ ∑ x ∈ box,
        moebiusSquareDiv x.1 * moebiusSquareDiv x.2 := hdrop
    _ = ∑ a ∈ s, ∑ b ∈ s, moebiusSquareDiv a * moebiusSquareDiv b :=
      Finset.sum_product' s s
        (fun a b ↦ moebiusSquareDiv a * moebiusSquareDiv b)
    _ = (∑ n ∈ s, moebiusSquareDiv n) ^ 2 := by
      rw [← Finset.sum_mul_sum]
      ring
    _ ≤ ((2 / 3 : ℝ) * (Real.log (N : ℝ) + 3)) ^ 2 := by
      apply (sq_le_sq₀ hsumNonneg hrightNonneg).2
      simpa only [s, moebiusSquareDiv, ArithmeticFunction.coe_mk,
        moebiusSquare] using hfirst
    _ = (4 / 9 : ℝ) * (Real.log (N : ℝ) + 3) ^ 2 := by ring

def squarefreeLcmPairs (Z B : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc 0 Z ×ˢ Finset.Ioc 0 Z).filter
    (fun p => Nat.lcm p.1 p.2 ≤ B ∧ Squarefree p.1 ∧ Squarefree p.2)

abbrev GcdDecompositionTriple := Σ _a : ℕ, Σ _b : ℕ, ℕ

def gcdDecompositionTriples (Z B : ℕ) :
    Finset GcdDecompositionTriple :=
  ((Finset.Ioc 0 Z).filter Squarefree).sigma (fun a =>
    ((Finset.Ioc 0 Z).filter Squarefree).sigma (fun b =>
      Finset.Ioc 0 (B / (a * b))))

def decomposeLcmPair (p : ℕ × ℕ) : GcdDecompositionTriple :=
  ⟨p.1 / Nat.gcd p.1 p.2,
    ⟨p.2 / Nat.gcd p.1 p.2, Nat.gcd p.1 p.2⟩⟩

theorem pairMass_eq_card_squarefreeLcmPairs (Z B : ℕ) :
    (∑ d ∈ Finset.Ioc 0 Z,
      ∑ e ∈ (Finset.Ioc 0 Z).filter (fun e => Nat.lcm d e ≤ B),
        (((ArithmeticFunction.moebius d : ℤ) : ℝ)) ^ 2 *
          (((ArithmeticFunction.moebius e : ℤ) : ℝ)) ^ 2) =
      ((squarefreeLcmPairs Z B).card : ℝ) := by
  unfold squarefreeLcmPairs
  rw [Finset.natCast_card_filter, Finset.sum_product]
  simp_rw [← Int.cast_pow, ArithmeticFunction.moebius_sq]
  apply Finset.sum_congr rfl
  intro d _hd
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _he
  by_cases hlcm : Nat.lcm d e ≤ B <;>
    by_cases hdSq : Squarefree d <;>
      by_cases heSq : Squarefree e <;> simp [hlcm, hdSq, heSq]

theorem lcm_eq_gcd_mul_div_mul_div
    {d e : ℕ} (hd : 0 < d) :
    Nat.lcm d e = Nat.gcd d e *
      ((d / Nat.gcd d e) * (e / Nat.gcd d e)) := by
  rw [← (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left e hd)).lcm_eq_mul,
    Nat.lcm_div (Nat.gcd_dvd_left d e) (Nat.gcd_dvd_right d e),
    Nat.mul_div_cancel' ((Nat.gcd_dvd_left d e).trans (Nat.dvd_lcm_left d e))]

theorem card_squarefreeLcmPairs_le_gcdDecompositionTriples
    (Z B : ℕ) :
    (squarefreeLcmPairs Z B).card ≤
      (gcdDecompositionTriples Z B).card := by
  apply Finset.card_le_card_of_injOn decomposeLcmPair
  · intro p hp
    rcases Finset.mem_filter.mp hp with
      ⟨hpProd, hlcm, hdSq, heSq⟩
    rcases Finset.mem_product.mp hpProd with ⟨hdZ, heZ⟩
    have hdPos : 0 < p.1 := (Finset.mem_Ioc.mp hdZ).1
    have hePos : 0 < p.2 := (Finset.mem_Ioc.mp heZ).1
    have hgPos : 0 < Nat.gcd p.1 p.2 :=
      Nat.gcd_pos_of_pos_left p.2 hdPos
    have haPos : 0 < p.1 / Nat.gcd p.1 p.2 :=
      Nat.div_pos
        (Nat.le_of_dvd hdPos (Nat.gcd_dvd_left p.1 p.2)) hgPos
    have hbPos : 0 < p.2 / Nat.gcd p.1 p.2 :=
      Nat.div_pos
        (Nat.le_of_dvd hePos (Nat.gcd_dvd_right p.1 p.2)) hgPos
    have haSq : Squarefree (p.1 / Nat.gcd p.1 p.2) :=
      hdSq.squarefree_of_dvd
        (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left p.1 p.2))
    have hbSq : Squarefree (p.2 / Nat.gcd p.1 p.2) :=
      heSq.squarefree_of_dvd
        (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right p.1 p.2))
    have hlcmEq := lcm_eq_gcd_mul_div_mul_div (e := p.2) hdPos
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨haPos, ?_⟩, haSq⟩, ?_⟩
    · exact (Nat.div_le_self p.1 _).trans (Finset.mem_Ioc.mp hdZ).2
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hbPos, ?_⟩, hbSq⟩, ?_⟩
    · exact (Nat.div_le_self p.2 _).trans (Finset.mem_Ioc.mp heZ).2
    change Nat.gcd p.1 p.2 ∈ Finset.Ioc 0
      (B / ((p.1 / Nat.gcd p.1 p.2) *
        (p.2 / Nat.gcd p.1 p.2)))
    apply Finset.mem_Ioc.mpr
    refine ⟨hgPos, (Nat.le_div_iff_mul_le (Nat.mul_pos haPos hbPos)).2 ?_⟩
    simpa only [← hlcmEq] using hlcm
  · intro p _hp q _hq hpq
    apply Prod.ext
    · have hfirst := congrArg
        (fun x : GcdDecompositionTriple => x.1 * x.2.2) hpq
      calc
        p.1 = (p.1 / Nat.gcd p.1 p.2) * Nat.gcd p.1 p.2 :=
          (Nat.div_mul_cancel (Nat.gcd_dvd_left p.1 p.2)).symm
        _ = (q.1 / Nat.gcd q.1 q.2) * Nat.gcd q.1 q.2 := by
          simpa only [decomposeLcmPair] using hfirst
        _ = q.1 := Nat.div_mul_cancel (Nat.gcd_dvd_left q.1 q.2)
    · have hsecond := congrArg
        (fun x : GcdDecompositionTriple => x.2.1 * x.2.2) hpq
      calc
        p.2 = (p.2 / Nat.gcd p.1 p.2) * Nat.gcd p.1 p.2 :=
          (Nat.div_mul_cancel (Nat.gcd_dvd_right p.1 p.2)).symm
        _ = (q.2 / Nat.gcd q.1 q.2) * Nat.gcd q.1 q.2 := by
          simpa only [decomposeLcmPair] using hsecond
        _ = q.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right q.1 q.2)

theorem card_gcdDecompositionTriples (Z B : ℕ) :
    ((gcdDecompositionTriples Z B).card : ℝ) =
      ∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree,
        ∑ b ∈ (Finset.Ioc 0 Z).filter Squarefree,
          ((B / (a * b) : ℕ) : ℝ) := by
  simp [gcdDecompositionTriples, Finset.card_sigma, Nat.card_Ioc]

theorem sum_inv_squarefree_eq_moebiusSquareMoment (Z : ℕ) :
    (∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree, (a : ℝ)⁻¹) =
      ∑ a ∈ Finset.Ioc 0 Z,
        (((ArithmeticFunction.moebius a : ℤ) : ℝ)) ^ 2 / (a : ℝ) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _ha
  rw [← Int.cast_pow, ArithmeticFunction.moebius_sq]
  by_cases haSq : Squarefree a <;> simp [haSq]

theorem sum_cast_div_le_squarefreeMoment_sq (Z B : ℕ) :
    (∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree,
      ∑ b ∈ (Finset.Ioc 0 Z).filter Squarefree,
        ((B / (a * b) : ℕ) : ℝ)) ≤
      (B : ℝ) *
        (∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree, (a : ℝ)⁻¹) ^ 2 := by
  calc
    _ ≤ ∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree,
        ∑ b ∈ (Finset.Ioc 0 Z).filter Squarefree,
          (B : ℝ) / ((a * b : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro a _ha
      apply Finset.sum_le_sum
      intro b _hb
      exact Nat.cast_div_le
    _ = _ := by
      rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      have ha0 : (a : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).1.ne'
      have hb0 : (b : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1).1.ne'
      push_cast
      field_simp

theorem sum_sq_moebius_pair_lcm_le
    {Z B : ℕ} (hZ : 1 ≤ Z) :
    (∑ d ∈ Finset.Ioc 0 Z,
      ∑ e ∈ (Finset.Ioc 0 Z).filter
        (fun e => Nat.lcm d e ≤ B),
        (((ArithmeticFunction.moebius d : ℤ) : ℝ)) ^ 2 *
          (((ArithmeticFunction.moebius e : ℤ) : ℝ)) ^ 2) ≤
      (B : ℝ) *
        ((2 / 3 : ℝ) * (Real.log (Z : ℝ) + 3)) ^ 2 := by
  rw [pairMass_eq_card_squarefreeLcmPairs]
  have hcardNat := card_squarefreeLcmPairs_le_gcdDecompositionTriples Z B
  have hcardReal :
      ((squarefreeLcmPairs Z B).card : ℝ) ≤
        ((gcdDecompositionTriples Z B).card : ℝ) := by
    exact_mod_cast hcardNat
  have hmoment := sum_sq_moebius_div_le_two_thirds hZ
  have hmoment' :
      (∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree, (a : ℝ)⁻¹) ≤
        (2 / 3 : ℝ) * (Real.log (Z : ℝ) + 3) := by
    rw [sum_inv_squarefree_eq_moebiusSquareMoment]
    exact hmoment
  have hsumNonneg :
      0 ≤ ∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree, (a : ℝ)⁻¹ :=
    Finset.sum_nonneg fun a _ha => inv_nonneg.mpr (Nat.cast_nonneg a)
  have hrightNonneg :
      0 ≤ (2 / 3 : ℝ) * (Real.log (Z : ℝ) + 3) := by
    have hlog : 0 ≤ Real.log (Z : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hZ)
    positivity
  calc
    ((squarefreeLcmPairs Z B).card : ℝ) ≤
        ((gcdDecompositionTriples Z B).card : ℝ) := hcardReal
    _ = ∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree,
        ∑ b ∈ (Finset.Ioc 0 Z).filter Squarefree,
          ((B / (a * b) : ℕ) : ℝ) := card_gcdDecompositionTriples Z B
    _ ≤ (B : ℝ) *
        (∑ a ∈ (Finset.Ioc 0 Z).filter Squarefree, (a : ℝ)⁻¹) ^ 2 :=
      sum_cast_div_le_squarefreeMoment_sq Z B
    _ ≤ (B : ℝ) *
        ((2 / 3 : ℝ) * (Real.log (Z : ℝ) + 3)) ^ 2 := by
      apply mul_le_mul_of_nonneg_left
      · exact (sq_le_sq₀ hsumNonneg hrightNonneg).2 hmoment'
      · positivity

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff
open scoped ArithmeticFunction.vonMangoldt

noncomputable def vaughanThirdCoefficient
    (U V : ℝ) (t : ℕ) : ℝ :=
  ∑ md ∈ t.divisorsAntidiagonal.filter
      (fun md : ℕ × ℕ ↦
        (md.1 : ℝ) ≤ U ∧ (md.2 : ℝ) ≤ V),
    ArithmeticFunction.vonMangoldt md.1 *
      (ArithmeticFunction.moebius md.2 : ℝ)

theorem abs_vaughanThirdCoefficient_le_log
    (U V : ℝ) (t : ℕ) :
    |vaughanThirdCoefficient U V t| ≤ Real.log t := by
  unfold vaughanThirdCoefficient
  calc
    _ ≤ ∑ md ∈ t.divisorsAntidiagonal.filter
        (fun md : ℕ × ℕ ↦ (md.1 : ℝ) ≤ U ∧ (md.2 : ℝ) ≤ V),
        ArithmeticFunction.vonMangoldt md.1 := by
      rw [← Real.norm_eq_abs]
      apply norm_sum_le_of_le
      intro md _hmd
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
        (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := md.2))
    _ ≤ ∑ md ∈ t.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt md.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun md _hmd _hnot ↦ ArithmeticFunction.vonMangoldt_nonneg)
    _ = ∑ m ∈ t.divisors, ArithmeticFunction.vonMangoldt m :=
      Nat.sum_divisorsAntidiagonal (fun m _d ↦ ArithmeticFunction.vonMangoldt m)
    _ = Real.log t := ArithmeticFunction.vonMangoldt_sum

theorem norm_vaughanThirdCoefficient_le_log
    (U V : ℝ) (t : ℕ) :
    ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ)‖ ≤ Real.log t := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_vaughanThirdCoefficient_le_log U V t

theorem norm_vaughanThirdCoefficient_mul_character_le_log
    (U V : ℝ) (t q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t‖ ≤ Real.log t := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one t)).trans
    (norm_vaughanThirdCoefficient_le_log U V t)

theorem norm_vaughanThirdCoefficient_mul_character_le_log_cutoff
    {U V : ℝ} {t q : ℕ} (χ : DirichletCharacter ℂ q)
    (ht : 0 < t) (htU : (t : ℝ) ≤ U) :
    ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t‖ ≤ Real.log U :=
  (norm_vaughanThirdCoefficient_mul_character_le_log U V t q χ).trans
    (Real.log_le_log (by exact_mod_cast ht) htU)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff

theorem primitiveRawEndpointMaximum_nonneg
    (x d : ℕ) (ψ : primitiveCharacters d) :
    0 ≤ primitiveRawEndpointMaximum x d ψ := by
  unfold primitiveRawEndpointMaximum
  split_ifs with hx
  · exact (norm_nonneg _).trans (Finset.le_sup'
      (fun y ↦ ‖twistedChebyshevSum y d ψ.1‖)
      (weightedEndpointRange_nonempty hx).choose_spec)
  · rfl

theorem sum_primitiveRawEndpointMaximum_nonneg (x d : ℕ) :
    0 ≤ ∑ ψ : primitiveCharacters d,
      primitiveRawEndpointMaximum x d ψ := by
  apply Finset.sum_nonneg
  intro ψ hψ
  exact primitiveRawEndpointMaximum_nonneg x d ψ

noncomputable local instance realCutoffDecidableForMeanNormalization
    (Q1 : ℝ) : DecidablePred (fun q : ℕ ↦ Q1 < (q : ℝ)) :=
  Classical.decPred _

noncomputable def vaughanSecondTermIndices (V : ℝ) (y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter (fun d : ℕ ↦ (d : ℝ) ≤ V)

def vaughanSecondTermFactorPairs (y : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc 0 y ×ˢ Finset.Ioc 0 y).filter
    (fun p ↦ p.1 * p.2 ≤ y)

theorem sum_divisorsAntidiagonal_up_to_eq_sum_secondTermFactorPairs
    {y : ℕ} {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) :
    (∑ n ∈ Finset.Ioc 0 y,
      ∑ p ∈ n.divisorsAntidiagonal, f p.1 p.2) =
      ∑ p ∈ vaughanSecondTermFactorPairs y, f p.1 p.2 :=
  sum_divisorsAntidiagonal_up_to_eq_sum_positiveFactorPairs f

theorem mem_secondTermFactorPairs_filter_iff
    {V : ℝ} {y : ℕ} (p : ℕ × ℕ) :
    p ∈ (vaughanSecondTermFactorPairs y).filter
        (fun p ↦ (p.2 : ℝ) ≤ V) ↔
      p.2 ∈ vaughanSecondTermIndices V y ∧
        p.1 ∈ Finset.Icc 1 (y / p.2) := by
  by_cases hp : p.2 = 0
  · simp [vaughanSecondTermFactorPairs, vaughanSecondTermIndices, hp]
  have hp0 : 0 < p.2 := Nat.pos_of_ne_zero hp
  have hmul := Nat.le_mul_of_pos_right p.1 hp0
  simp only [vaughanSecondTermFactorPairs, vaughanSecondTermIndices,
    Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_Icc,
    Nat.le_div_iff_mul_le hp0]
  by_cases hV : (p.2 : ℝ) ≤ V <;> simp [hV]
  omega

theorem card_vaughanSecondTermIndices_le_cutoff
    {V : ℝ} (hV : 1 ≤ V) (y : ℕ) :
    ((vaughanSecondTermIndices V y).card : ℝ) ≤ V := by
  have hsubset : vaughanSecondTermIndices V y ⊆ Finset.Icc 1 ⌊V⌋₊ := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdy, hdV⟩
    exact Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hdy).1, Nat.le_floor hdV⟩
  have hcard := Finset.card_le_card hsubset
  calc
    ((vaughanSecondTermIndices V y).card : ℝ) ≤
        ((Finset.Icc 1 ⌊V⌋₊).card : ℝ) := by exact_mod_cast hcard
    _ = (⌊V⌋₊ : ℝ) := by simp [Nat.card_Icc]
    _ ≤ V := Nat.floor_le (zero_le_one.trans hV)

noncomputable def dirichletCharacterSuffixMaximum
    (x b q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun a ↦ ‖dirichletCharacterIntervalSum a b q χ‖)
  else 0

theorem sum_log_sub_log_natPred_Icc (H : ℕ) :
    (∑ a ∈ Finset.Icc 2 H,
      (Real.log a - Real.log ((a - 1 : ℕ) : ℝ))) = Real.log H := by
  induction H with
  | zero => simp
  | succ H ih =>
      by_cases hH : 2 ≤ H + 1
      · rw [Finset.sum_Icc_succ_top hH, ih]
        have hpred : H + 1 - 1 = H := by omega
        rw [hpred]
        ring
      · have hzero : H = 0 := by omega
        subst H
        simp

theorem sum_character_mul_log_eq_sum_logIncrement_mul_suffixes
    (H q : ℕ) (χ : DirichletCharacter ℂ q) :
    (∑ h ∈ Finset.Icc 1 H, χ h * (Real.log h : ℂ)) =
      ∑ a ∈ Finset.Icc 2 H,
        ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          dirichletCharacterIntervalSum a H q χ := by
  have htail (a : ℕ) (ha : a ∈ Finset.Icc 2 H) :
      dirichletCharacterIntervalSum a H q χ =
        ∑ h ∈ Finset.Icc 1 H, if a ≤ h then χ h else 0 := by
    have hfinset :
        Finset.Icc a H =
          (Finset.Icc 1 H).filter (fun h : ℕ ↦ a ≤ h) := by
      have haBounds := Finset.mem_Icc.mp ha
      ext h
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    rw [dirichletCharacterIntervalSum, hfinset, Finset.sum_filter]
  symm
  calc
    (∑ a ∈ Finset.Icc 2 H,
        ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          dirichletCharacterIntervalSum a H q χ) =
        ∑ a ∈ Finset.Icc 2 H,
          ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ h ∈ Finset.Icc 1 H, if a ≤ h then χ h else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [htail a ha]
    _ = ∑ h ∈ Finset.Icc 1 H,
        ∑ a ∈ Finset.Icc 2 H,
          ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            (if a ≤ h then χ h else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ h ∈ Finset.Icc 1 H, χ h * (Real.log h : ℂ) := by
      apply Finset.sum_congr rfl
      intro h hh
      have hfilter :
          (Finset.Icc 2 H).filter (fun a : ℕ ↦ a ≤ h) =
            Finset.Icc 2 h := by
        have hhBounds := Finset.mem_Icc.mp hh
        ext a
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      have hsumCast :
          (∑ a ∈ Finset.Icc 2 h,
            ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ)) =
              (Real.log h : ℂ) :=
        by
          rw [← Complex.ofReal_sum]
          exact congrArg (fun r : ℝ ↦ (r : ℂ))
            (sum_log_sub_log_natPred_Icc h)
      calc
        (∑ a ∈ Finset.Icc 2 H,
            ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
              (if a ≤ h then χ h else 0)) =
            (∑ a ∈ Finset.Icc 2 H,
              if a ≤ h then
                ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ)
              else 0) * χ h := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _ha
          split_ifs <;> simp
        _ = (∑ a ∈ Finset.Icc 2 h,
              ((Real.log a - Real.log ((a - 1 : ℕ) : ℝ) : ℝ) : ℂ)) * χ h := by
          rw [← Finset.sum_filter, hfilter]
        _ = χ h * (Real.log h : ℂ) := by
          rw [hsumCast]
          exact mul_comm _ _

theorem norm_dirichletCharacterIntervalSum_le_suffixMaximum
    {a x b q : ℕ} (ha : a ∈ Finset.Icc 1 x)
    (χ : DirichletCharacter ℂ q) :
    ‖dirichletCharacterIntervalSum a b q χ‖ ≤
      dirichletCharacterSuffixMaximum x b q χ := by
  unfold dirichletCharacterSuffixMaximum
  split_ifs with hx
  · exact Finset.le_sup' (fun c ↦ ‖dirichletCharacterIntervalSum c b q χ‖) ha
  · exact False.elim
      (hx ((Finset.mem_Icc.mp ha).1.trans (Finset.mem_Icc.mp ha).2))

theorem norm_sum_character_mul_log_le_log_mul_suffixMaximum
    {H x q : ℕ} (hH : H ≤ x) (hx : 1 ≤ x)
    (χ : DirichletCharacter ℂ q) :
    ‖∑ h ∈ Finset.Icc 1 H, χ h * (Real.log h : ℂ)‖ ≤
      Real.log x * dirichletCharacterSuffixMaximum x H q χ := by
  rw [sum_character_mul_log_eq_sum_logIncrement_mul_suffixes]
  have hmaxNonneg :
      0 ≤ dirichletCharacterSuffixMaximum x H q χ :=
    (norm_nonneg (dirichletCharacterIntervalSum 1 H q χ)).trans
      (norm_dirichletCharacterIntervalSum_le_suffixMaximum
        (Finset.mem_Icc.mpr ⟨le_rfl, hx⟩) χ)
  calc
    _ ≤ ∑ a ∈ Finset.Icc 2 H,
        (Real.log a - Real.log ((a - 1 : ℕ) : ℝ)) *
          dirichletCharacterSuffixMaximum x H q χ := by
      apply norm_sum_le_of_le
      intro a ha
      have haBounds := Finset.mem_Icc.mp ha
      have hpredPos : 0 < ((a - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < a - 1 by omega)
      have hpredLe : ((a - 1 : ℕ) : ℝ) ≤ (a : ℝ) := by
        exact_mod_cast Nat.sub_le a 1
      have hdelta :
          0 ≤ Real.log a - Real.log ((a - 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (Real.log_le_log hpredPos hpredLe)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdelta]
      gcongr
      exact norm_dirichletCharacterIntervalSum_le_suffixMaximum
        (Finset.mem_Icc.mpr ⟨by omega, haBounds.2.trans hH⟩) χ
    _ = Real.log H * dirichletCharacterSuffixMaximum x H q χ := by
      rw [← Finset.sum_mul, sum_log_sub_log_natPred_Icc]
    _ ≤ Real.log x * dirichletCharacterSuffixMaximum x H q χ := by
      by_cases hHzero : H = 0
      · subst H
        simp only [Nat.cast_zero, Real.log_zero, zero_mul]
        exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hx)) hmaxNonneg
      · apply mul_le_mul_of_nonneg_right _ hmaxNonneg
        exact Real.log_le_log
          (by exact_mod_cast (Nat.pos_of_ne_zero hHzero))
          (by exact_mod_cast hH)

theorem sum_inv_vaughanSecondTermIndices_le_one_add_log
    {V : ℝ} (hV : 1 ≤ V) (y : ℕ) :
    (∑ d ∈ vaughanSecondTermIndices V y, ((d : ℝ))⁻¹) ≤
      1 + Real.log V := by
  have hsubset :
      vaughanSecondTermIndices V y ⊆ Finset.Icc 1 ⌊V⌋₊ := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdy, hdV⟩
    exact Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hdy).1, Nat.le_floor hdV⟩
  calc
    (∑ d ∈ vaughanSecondTermIndices V y, ((d : ℝ))⁻¹) ≤
        ∑ d ∈ Finset.Icc 1 ⌊V⌋₊, ((d : ℝ))⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro d _hd _hnot
      positivity
    _ = ((harmonic ⌊V⌋₊ : ℚ) : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ 1 + Real.log V := harmonic_floor_le_one_add_log V hV

theorem norm_dirichletCharacterIntervalSum_level_one_le_upper
    {a b : ℕ} (ha : 1 ≤ a) (chi : DirichletCharacter ℂ 1) :
    ‖dirichletCharacterIntervalSum a b 1 chi‖ ≤ (b : ℝ) := by
  have h := norm_sum_le_of_le (Finset.Icc a b) fun n _ => chi.norm_le_one n
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc] at h
  exact h.trans (by exact_mod_cast (show b + 1 - a ≤ b by omega))

noncomputable def vaughanThirdSmallIndices (U : ℝ) (y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter (fun t : ℕ ↦ (t : ℝ) ≤ U)

noncomputable def vaughanThirdLargeIndices (U V : ℝ) (y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter
    (fun t : ℕ ↦ U < (t : ℝ) ∧ (t : ℝ) ≤ U * V)

noncomputable def vaughanTwistedSumThreeSmall
    (U V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ t ∈ vaughanThirdSmallIndices U y,
    ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t *
      dirichletCharacterIntervalSum 1 (y / t) q χ

noncomputable def vaughanTwistedSumThreeLarge
    (U V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ t ∈ vaughanThirdLargeIndices U V y,
    ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t *
      dirichletCharacterIntervalSum 1 (y / t) q χ

theorem mem_positiveFactorPairs_iff
    {y : ℕ} (p : ℕ × ℕ) :
    p ∈ positiveFactorPairs y ↔
      p.1 ∈ Finset.Icc 1 y ∧ p.2 ∈ Finset.Icc 1 (y / p.1) := by
  by_cases hp : p.1 = 0
  · simp [positiveFactorPairs, hp]
  have hp0 : 0 < p.1 := Nat.pos_of_ne_zero hp
  have hmul := Nat.le_mul_of_pos_right p.2 hp0
  simp only [positiveFactorPairs, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Ioc, Finset.mem_Icc, Nat.le_div_iff_mul_le hp0, Nat.mul_comm p.1 p.2]
  omega

theorem vaughanThirdCoefficient_eq_zero_of_cutoffProduct_lt
    {U V : ℝ} (hU : 0 ≤ U) (_hV : 0 ≤ V) {t : ℕ}
    (ht : U * V < (t : ℝ)) :
    vaughanThirdCoefficient U V t = 0 := by
  unfold vaughanThirdCoefficient
  apply Finset.sum_eq_zero
  intro md hmd
  rcases Finset.mem_filter.mp hmd with ⟨hmd, hcut⟩
  have hanti := Nat.mem_divisorsAntidiagonal.mp hmd
  have hle : (t : ℝ) ≤ U * V := by
    calc
      (t : ℝ) = (md.1 : ℝ) * (md.2 : ℝ) := by
        exact_mod_cast hanti.1.symm
      _ ≤ U * V := mul_le_mul hcut.1 hcut.2 (Nat.cast_nonneg _) hU
  exact False.elim ((not_le_of_gt ht) hle)

theorem card_vaughanThirdSmallIndices_le_cutoff
    {U : ℝ} (hU : 1 ≤ U) (y : ℕ) :
    ((vaughanThirdSmallIndices U y).card : ℝ) ≤ U :=
  card_vaughanSecondTermIndices_le_cutoff hU y

theorem norm_vaughanTwistedSumThreeSmall_le_log_mul_sum_prefix
    {U V : ℝ} {y q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖vaughanTwistedSumThreeSmall U V y q χ‖ ≤
      Real.log U *
        ∑ t ∈ vaughanThirdSmallIndices U y,
          ‖dirichletCharacterIntervalSum 1 (y / t) q χ‖ := by
  unfold vaughanTwistedSumThreeSmall
  rw [Finset.mul_sum]
  apply norm_sum_le_of_le
  intro t ht
  rcases Finset.mem_filter.mp ht with ⟨hty, htU⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (norm_vaughanThirdCoefficient_mul_character_le_log_cutoff χ
      (Finset.mem_Icc.mp hty).1 htU) (norm_nonneg _)

theorem norm_dirichletCharacterPrefixSum_le_upper
    {b q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖dirichletCharacterIntervalSum 1 b q χ‖ ≤ (b : ℝ) := by
  simpa [dirichletCharacterIntervalSum, Nat.card_Icc] using
    norm_sum_le_of_le (Finset.Icc 1 b) (fun n _ => χ.norm_le_one n)

theorem norm_vaughanTwistedSumThreeSmall_level_one_le_endpoint_mul_log_mul_one_add_log
    {U V : ℝ} {y : ℕ} (hU : 1 ≤ U)
    (χ : DirichletCharacter ℂ 1) :
    ‖vaughanTwistedSumThreeSmall U V y 1 χ‖ ≤
      (y : ℝ) * Real.log U * (1 + Real.log U) := by
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU
  calc
    ‖vaughanTwistedSumThreeSmall U V y 1 χ‖ ≤
        Real.log U *
          ∑ t ∈ vaughanThirdSmallIndices U y,
            ‖dirichletCharacterIntervalSum 1 (y / t) 1 χ‖ :=
      norm_vaughanTwistedSumThreeSmall_le_log_mul_sum_prefix χ
    _ ≤ Real.log U *
        ∑ t ∈ vaughanThirdSmallIndices U y,
          (y : ℝ) * ((t : ℝ))⁻¹ := by
      gcongr with t _ht
      calc
        ‖dirichletCharacterIntervalSum 1 (y / t) 1 χ‖ ≤
            ((y / t : ℕ) : ℝ) :=
          norm_dirichletCharacterPrefixSum_le_upper χ
        _ ≤ (y : ℝ) / (t : ℝ) := Nat.cast_div_le
        _ = (y : ℝ) * ((t : ℝ))⁻¹ := by rw [div_eq_mul_inv]
    _ = (y : ℝ) * Real.log U *
        ∑ t ∈ vaughanThirdSmallIndices U y, ((t : ℝ))⁻¹ := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ (y : ℝ) * Real.log U * (1 + Real.log U) := by
      gcongr
      simpa [vaughanThirdSmallIndices, vaughanSecondTermIndices] using
        sum_inv_vaughanSecondTermIndices_le_one_add_log hU y

theorem norm_vaughanTwistedSumThreeSmall_level_one_lt_endpoint_mul_log_sq
    {U V : ℝ} {x y : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U) (hyx : y ≤ x)
    (χ : DirichletCharacter ℂ 1) :
    ‖vaughanTwistedSumThreeSmall U V y 1 χ‖ <
      (x : ℝ) * (Real.log ((x : ℝ) * U)) ^ 2 := by
  have hxpos : (0 : ℝ) < x := by
    exact_mod_cast (show 0 < x by omega)
  have hxone : (1 : ℝ) < x := by
    exact_mod_cast (show 1 < x by omega)
  have hUpos : (0 : ℝ) < U := zero_lt_one.trans_le hU
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU
  have hlogTwo : (2 / 3 : ℝ) < Real.log 2 := by
    convert Real.lt_log_one_add_of_pos (x := (1 : ℝ)) (by norm_num) using 1 <;>
      norm_num
  have hlogFour : (4 / 3 : ℝ) < Real.log 4 := by
    calc
      (4 / 3 : ℝ) = 2 * (2 / 3) := by ring
      _ < 2 * Real.log 2 := by nlinarith
      _ = Real.log 4 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num,
          Real.log_mul (by norm_num) (by norm_num)]
        ring
  have hlogFourLe : Real.log (4 : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  have hlogx : 1 < Real.log (x : ℝ) := by linarith
  have hlogStrict :
      Real.log U * (1 + Real.log U) <
        (Real.log ((x : ℝ) * U)) ^ 2 := by
    rw [Real.log_mul hxpos.ne' hUpos.ne']
    have hterm :
        0 ≤ Real.log U * (2 * Real.log (x : ℝ) - 1) :=
      mul_nonneg hlogU (by linarith)
    have hsquare : 0 < (Real.log (x : ℝ)) ^ 2 :=
      sq_pos_of_pos (zero_lt_one.trans hlogx)
    nlinarith
  have hfactor :
      0 ≤ Real.log U * (1 + Real.log U) := by positivity
  calc
    ‖vaughanTwistedSumThreeSmall U V y 1 χ‖ ≤
        (y : ℝ) * Real.log U * (1 + Real.log U) :=
      norm_vaughanTwistedSumThreeSmall_level_one_le_endpoint_mul_log_mul_one_add_log
        hU χ
    _ ≤ (x : ℝ) * (Real.log U * (1 + Real.log U)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hyx) hfactor
    _ < (x : ℝ) * (Real.log ((x : ℝ) * U)) ^ 2 :=
      mul_lt_mul_of_pos_left hlogStrict hxpos

theorem norm_vaughanTwistedSumThreeSmall_lt_sqrt_mul_cutoff_mul_log_sq
    {Q U V : ℝ} {x y q : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U)
    (hq : 1 < q) (hqQ : (q : ℝ) ≤ Q)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ))
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ‖vaughanTwistedSumThreeSmall U V y q χ‖ <
      Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast Nat.zero_lt_of_lt hq
  have hsqrtq : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hqpos
  have hlogq : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast hq)
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU
  have hxone : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hsqrtxlt : Real.sqrt (x : ℝ) < (x : ℝ) :=
    Real.sqrt_lt_self_iff.mpr hxone
  have hxUpos : 0 < (x : ℝ) * U := by positivity
  have hU_lt_xU : U < (x : ℝ) * U := by nlinarith
  have hq_lt_xU : (q : ℝ) < (x : ℝ) * U :=
    (hqQ.trans hQsqrt).trans_lt (hsqrtxlt.trans_le (by nlinarith))
  have hlogU_lt : Real.log U < Real.log ((x : ℝ) * U) :=
    Real.strictMonoOn_log hUpos hxUpos hU_lt_xU
  have hlogq_lt : Real.log (q : ℝ) < Real.log ((x : ℝ) * U) :=
    Real.strictMonoOn_log hqpos hxUpos hq_lt_xU
  have hlogxUpos : 0 < Real.log ((x : ℝ) * U) :=
    Real.log_pos (hxone.trans_le (by nlinarith))
  have hlogs :
      Real.log U * Real.log (q : ℝ) <
        (Real.log ((x : ℝ) * U)) ^ 2 := by
    calc
      Real.log U * Real.log (q : ℝ) <
          Real.log ((x : ℝ) * U) * Real.log (q : ℝ) :=
        mul_lt_mul_of_pos_right hlogU_lt hlogq
      _ < Real.log ((x : ℝ) * U) * Real.log ((x : ℝ) * U) :=
        mul_lt_mul_of_pos_left hlogq_lt hlogxUpos
      _ = (Real.log ((x : ℝ) * U)) ^ 2 := by ring
  have hprefix (t : ℕ) (_ht : t ∈ vaughanThirdSmallIndices U y) :
      ‖dirichletCharacterIntervalSum 1 (y / t) q χ‖ ≤
        Real.sqrt (q : ℝ) * Real.log (q : ℝ) :=
    (norm_dirichletCharacterIntervalSum_lt_sqrt_mul_log
      hq χ hχ 1 (y / t)).le
  calc
    ‖vaughanTwistedSumThreeSmall U V y q χ‖ ≤
        Real.log U *
          ∑ t ∈ vaughanThirdSmallIndices U y,
            ‖dirichletCharacterIntervalSum 1 (y / t) q χ‖ :=
      norm_vaughanTwistedSumThreeSmall_le_log_mul_sum_prefix χ
    _ ≤ Real.log U *
        ∑ _t ∈ vaughanThirdSmallIndices U y,
          Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
      gcongr with t ht
      exact hprefix t ht
    _ = Real.log U * ((vaughanThirdSmallIndices U y).card : ℝ) *
        (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) := by
      simp [mul_assoc]
    _ ≤ Real.log U * U *
        (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) := by
      gcongr
      exact card_vaughanThirdSmallIndices_le_cutoff hU y
    _ = Real.sqrt (q : ℝ) * U *
        (Real.log U * Real.log (q : ℝ)) := by ring
    _ < Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
      gcongr

noncomputable def vaughanThirdLargeDyadicExponents
  (U V : ℝ) (x : ℕ) : Finset ℕ :=
  (dyadicExponentRange ⌊U * V⌋₊).filter (fun alpha ↦
    let M : ℕ := 2 ^ alpha
    U / 2 < (M : ℝ) ∧ (M : ℝ) ≤ U * V ∧ M < x)

noncomputable def vaughanThirdLargeDyadicIndices
    (U V : ℝ) (x alpha : ℕ) : Finset ℕ :=
  vaughanThirdLargeIndices U V x ∩ dyadicBlock alpha

def vaughanThirdLargeDyadicRIndices
    (x alpha : ℕ) : Finset ℕ :=
  Finset.Icc 1 (x / 2 ^ alpha)

theorem card_vaughanThirdLargeDyadicExponents_le_log
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (x : ℕ) :
    ((vaughanThirdLargeDyadicExponents U V x).card : ℝ) ≤
      Real.log (2 * U * V) / Real.log 2 := by
  have hUnonneg : 0 ≤ U := zero_le_one.trans hU
  have hUV : 1 ≤ U * V := by
    calc
      1 ≤ U := hU
      _ = U * 1 := (mul_one U).symm
      _ ≤ U * V := mul_le_mul_of_nonneg_left hV hUnonneg
  have hfloorPos : 0 < ⌊U * V⌋₊ := Nat.floor_pos.mpr hUV
  have hfloorLe : (⌊U * V⌋₊ : ℝ) ≤ U * V :=
    Nat.floor_le (zero_le_one.trans hUV)
  calc
    ((vaughanThirdLargeDyadicExponents U V x).card : ℝ) ≤
        ((dyadicExponentRange ⌊U * V⌋₊).card : ℝ) := by
      rw [vaughanThirdLargeDyadicExponents]
      exact_mod_cast Finset.card_filter_le
        (dyadicExponentRange ⌊U * V⌋₊) _
    _ ≤ Real.log (2 * (⌊U * V⌋₊ : ℝ)) / Real.log 2 :=
      card_dyadicExponentRange_le_log hfloorPos
    _ ≤ Real.log (2 * U * V) / Real.log 2 := by
      apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
      apply Real.log_le_log (by positivity)
      calc
        2 * (⌊U * V⌋₊ : ℝ) ≤ 2 * (U * V) :=
          mul_le_mul_of_nonneg_left hfloorLe (by norm_num)
        _ = 2 * U * V := by ring

noncomputable def vaughanTwistedSumThreeLargeEndpointMaximum
    (U V : ℝ) (x q : ℕ)
    (chi : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun y ↦ ‖vaughanTwistedSumThreeLarge U V y q chi‖)
  else 0

theorem le_two_mul_pow_two_mul_div_of_pow_two_lt
    {x alpha : ℕ} (hMlt : 2 ^ alpha < x) :
    x ≤ ((2 ^ alpha + 2 ^ alpha) * (x / 2 ^ alpha)) := by
  have hpos : 0 < 2 ^ alpha := by positivity
  have hdiv : 2 ^ alpha ≤ 2 ^ alpha * (x / 2 ^ alpha) := by
    simpa using Nat.mul_le_mul_left (2 ^ alpha) (Nat.div_pos hMlt.le hpos)
  have hmod := Nat.mod_lt x hpos
  have hid := Nat.mod_add_div x (2 ^ alpha)
  rw [add_mul]
  omega

theorem sum_norm_sq_vaughanThirdCoefficient_dyadic_le
    (U V : ℝ) (x alpha : ℕ) :
    (∑ t ∈ vaughanThirdLargeDyadicIndices U V x alpha,
      ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ)‖ ^ 2) ≤
      ((2 ^ alpha : ℕ) : ℝ) *
        (Real.log (2 * ((2 ^ alpha : ℕ) : ℝ))) ^ 2 := by
  classical
  let M : ℕ := 2 ^ alpha
  have hMpos : 0 < M := by positivity
  have hlogNonneg : 0 ≤ Real.log (2 * (M : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * M by omega))
  have hcard : (vaughanThirdLargeDyadicIndices U V x alpha).card ≤ M := by
    calc
      (vaughanThirdLargeDyadicIndices U V x alpha).card ≤
          (dyadicBlock alpha).card :=
        Finset.card_le_card Finset.inter_subset_right
      _ = M := by
        rw [dyadicBlock, Nat.card_Ioc, pow_succ]
        dsimp only [M]
        omega
  calc
    (∑ t ∈ vaughanThirdLargeDyadicIndices U V x alpha,
        ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ)‖ ^ 2) ≤
        ∑ _t ∈ vaughanThirdLargeDyadicIndices U V x alpha,
          (Real.log (2 * (M : ℝ))) ^ 2 := by
      apply Finset.sum_le_sum
      intro t ht
      have htBlock := (Finset.mem_inter.mp ht).2
      have htBounds := Finset.mem_Ioc.mp (show t ∈ dyadicBlock alpha from htBlock)
      have htpos : 0 < t := hMpos.trans htBounds.1
      have htUpperNat : t ≤ M + M := by
        calc
          t ≤ 2 ^ (alpha + 1) := htBounds.2
          _ = M + M := by
            rw [pow_succ]
            dsimp only [M]
            omega
      have htUpper : (t : ℝ) ≤ 2 * (M : ℝ) := by
        have htUpperNat' : t ≤ 2 * M := by omega
        exact_mod_cast htUpperNat'
      have hnorm : ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ)‖ ≤
          Real.log (2 * (M : ℝ)) :=
        (norm_vaughanThirdCoefficient_le_log U V t).trans
          (Real.log_le_log (by exact_mod_cast htpos) htUpper)
      exact (sq_le_sq₀ (norm_nonneg _) hlogNonneg).2 hnorm
    _ = ((vaughanThirdLargeDyadicIndices U V x alpha).card : ℝ) *
        (Real.log (2 * (M : ℝ))) ^ 2 := by simp
    _ ≤ (M : ℝ) * (Real.log (2 * (M : ℝ))) ^ 2 := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
    _ = ((2 ^ alpha : ℕ) : ℝ) *
        (Real.log (2 * ((2 ^ alpha : ℕ) : ℝ))) ^ 2 := by rfl

theorem sqrt_sum_norm_sq_vaughanThirdCoefficient_dyadic_le
    (U V : ℝ) (x alpha : ℕ) :
    Real.sqrt (∑ t ∈ vaughanThirdLargeDyadicIndices U V x alpha,
      ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ)‖ ^ 2) ≤
      Real.sqrt ((2 ^ alpha : ℕ) : ℝ) *
        Real.log (2 * ((2 ^ alpha : ℕ) : ℝ)) := by
  have henergy := sum_norm_sq_vaughanThirdCoefficient_dyadic_le U V x alpha
  have hlogNonneg :
      0 ≤ Real.log (2 * ((2 ^ alpha : ℕ) : ℝ)) :=
    Real.log_nonneg (by
      have hpow : (1 : ℝ) ≤ ((2 ^ alpha : ℕ) : ℝ) := by
        exact_mod_cast (by simpa using Nat.one_le_pow' alpha 1)
      nlinarith)
  calc
    Real.sqrt (∑ t ∈ vaughanThirdLargeDyadicIndices U V x alpha,
        ‖((vaughanThirdCoefficient U V t : ℝ) : ℂ)‖ ^ 2) ≤
        Real.sqrt (((2 ^ alpha : ℕ) : ℝ) *
          (Real.log (2 * ((2 ^ alpha : ℕ) : ℝ))) ^ 2) :=
      Real.sqrt_le_sqrt henergy
    _ = Real.sqrt ((2 ^ alpha : ℕ) : ℝ) *
        Real.log (2 * ((2 ^ alpha : ℕ) : ℝ)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs,
        abs_of_nonneg hlogNonneg]

noncomputable def vaughanFourthPairIndices (U V : ℝ) (y : ℕ) : Finset (ℕ × ℕ) :=
  (positiveFactorPairs y).filter (fun mk ↦
    U < (mk.1 : ℝ) ∧ V < (mk.2 : ℝ))

noncomputable def vaughanFourthDyadicExponents
    (U V : ℝ) (x : ℕ) : Finset ℕ :=
  (dyadicExponentRange ⌊(x : ℝ) / V⌋₊).filter (fun alpha ↦
    let M : ℕ := 2 ^ alpha
    U / 2 < (M : ℝ) ∧ (M : ℝ) < (x : ℝ) / V)

noncomputable def vaughanFourthDyadicMIndices
    (U V : ℝ) (x alpha : ℕ) : Finset ℕ :=
  (dyadicBlock alpha).filter (fun m ↦
    U < (m : ℝ) ∧ (m : ℝ) ≤ (x : ℝ) / V)

noncomputable def vaughanFourthDyadicKIndices
    (V : ℝ) (x alpha : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 (x / 2 ^ alpha)).filter (fun k ↦ V < (k : ℝ))

abbrev moebiusReal (n : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius n : ℤ) : ℝ)

def positiveNaturalsUpTo (N : ℕ) : Finset ℕ :=
  Finset.Ioc 0 N

theorem abs_moebiusReal_eq_sq (n : ℕ) :
    |moebiusReal n| = (moebiusReal n) ^ 2 := by
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;>
    simp [moebiusReal, h]

theorem gcd_lcm_mul_of_dvd_of_coprime
    {d g b : ℕ} (hg : g ∣ d) (hb : Nat.Coprime b d) :
    Nat.gcd d (g * b) = g ∧ Nat.lcm d (g * b) = d * b := by
  have hdEq : d = g * (d / g) := (Nat.mul_div_cancel' hg).symm
  have hcop : Nat.Coprime (d / g) b :=
    Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hg) hb.symm
  constructor
  · rw [hdEq, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  · rw [hdEq, Nat.lcm_mul_left, hcop.lcm_eq_mul]
    ac_rfl

theorem moebius_mul_moebius_div_lcm_eq_of_dvd_of_coprime
    {d g b : ℕ} (hd : 0 < d) (hbPos : 0 < b)
    (hg : g ∣ d) (hb : Nat.Coprime b d) :
    moebiusReal d * moebiusReal (g * b) / (Nat.lcm d (g * b) : ℝ) =
      (moebiusReal d * moebiusReal g / (d : ℝ)) * (moebiusReal b / (b : ℝ)) := by
  have hcop : Nat.Coprime g b := (hb.coprime_dvd_right hg).symm
  have hmu :=
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  have hmuR : moebiusReal (g * b) = moebiusReal g * moebiusReal b := by exact_mod_cast hmu
  rw [hmuR, (gcd_lcm_mul_of_dvd_of_coprime hg hb).2]
  push_cast
  field_simp

def moebiusLcmFiberIndices (d Z B : ℕ) : Finset (Σ _g : ℕ, ℕ) :=
  d.divisors.sigma (fun g =>
    (positiveNaturalsUpTo (min (Z / g) (B / d))).filter
      (fun b => Nat.Coprime b d))

theorem abs_sum_moebius_mul_moebius_div_lcm_fiber_le
    {d Z B : ℕ} (hdZ : d ∈ positiveNaturalsUpTo Z) :
    |∑ e ∈ (positiveNaturalsUpTo Z).filter (fun e => Nat.lcm d e ≤ B),
      moebiusReal d * moebiusReal e / (Nat.lcm d e : ℝ)| ≤
      (moebiusReal d) ^ 2 * (d.divisors.card : ℝ) / (d : ℝ) := by
  have hdPos : 0 < d := (Finset.mem_Ioc.mp hdZ).1
  by_cases hdSq : Squarefree d
  · have hreindex :
        (∑ e ∈ (positiveNaturalsUpTo Z).filter (fun e => Nat.lcm d e ≤ B),
          moebiusReal d * moebiusReal e / (Nat.lcm d e : ℝ)) =
        ∑ x ∈ moebiusLcmFiberIndices d Z B,
          (moebiusReal d * moebiusReal x.1 / (d : ℝ)) *
            (moebiusReal x.2 / (x.2 : ℝ)) := by
      apply Finset.sum_bij_ne_zero
          (fun e _he _hne => ⟨Nat.gcd d e, e / Nat.gcd d e⟩)
      · intro e he hne
        rcases Finset.mem_filter.mp he with ⟨heZ, hlcm⟩
        have hePos : 0 < e := (Finset.mem_Ioc.mp heZ).1
        have hmuE : ArithmeticFunction.moebius e ≠ 0 := by
          intro hzero
          apply hne
          simp [moebiusReal, hzero]
        have heSq := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmuE
        have hgPos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e hdPos
        have hgDvd : Nat.gcd d e ∣ d := Nat.gcd_dvd_left d e
        have hbCop : Nat.Coprime (e / Nat.gcd d e) d := by
          simpa only [Nat.gcd_comm] using
            Nat.coprime_div_gcd_of_squarefree heSq hdPos.ne'
        have hbPos : 0 < e / Nat.gcd d e :=
          Nat.div_pos (Nat.le_of_dvd hePos (Nat.gcd_dvd_right d e)) hgPos
        have heEq : e = Nat.gcd d e * (e / Nat.gcd d e) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)).symm
        have hlcmEq : Nat.lcm d e = d * (e / Nat.gcd d e) := by
          calc
            Nat.lcm d e =
                Nat.lcm d (Nat.gcd d e * (e / Nat.gcd d e)) := by rw [← heEq]
            _ = d * (e / Nat.gcd d e) :=
              (gcd_lcm_mul_of_dvd_of_coprime hgDvd hbCop).2
        apply Finset.mem_sigma.mpr
        refine ⟨Nat.mem_divisors.mpr ⟨hgDvd, hdPos.ne'⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hbPos, ?_⟩, hbCop⟩⟩
        exact le_min (Nat.div_le_div_right (Finset.mem_Ioc.mp heZ).2)
          ((Nat.le_div_iff_mul_le hdPos).2
            (by simpa only [Nat.mul_comm, ← hlcmEq] using hlcm))
      · intro e₁ he₁ hn₁ e₂ he₂ hn₂ h
        have hprod := congrArg
          (fun x : Σ _g : ℕ, ℕ => x.1 * x.2) h
        calc
          e₁ = Nat.gcd d e₁ * (e₁ / Nat.gcd d e₁) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e₁)).symm
          _ = Nat.gcd d e₂ * (e₂ / Nat.gcd d e₂) := by
            simpa only using hprod
          _ = e₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e₂)
      · rintro ⟨g, b⟩ hx hne
        rcases Finset.mem_sigma.mp hx with ⟨hgMem, hbMem⟩
        rcases Finset.mem_filter.mp hbMem with ⟨hbRange, hbCop⟩
        have hgDvd := Nat.dvd_of_mem_divisors hgMem
        have hgPos := Nat.pos_of_mem_divisors hgMem
        have hbData := Finset.mem_Ioc.mp hbRange
        have hdata := gcd_lcm_mul_of_dvd_of_coprime hgDvd hbCop
        refine ⟨g * b, ?_, ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hgPos hbData.1, ?_⟩, ?_⟩
          · simpa only [Nat.mul_comm] using
              (Nat.le_div_iff_mul_le hgPos).mp (le_min_iff.mp hbData.2).1
          · rw [hdata.2]
            simpa only [Nat.mul_comm] using
              (Nat.le_div_iff_mul_le hdPos).mp (le_min_iff.mp hbData.2).2
        · rw [moebius_mul_moebius_div_lcm_eq_of_dvd_of_coprime hdPos hbData.1 hgDvd hbCop]
          exact hne
        · apply Sigma.ext hdata.1
          simp only [hdata.1, Nat.mul_div_cancel_left b hgPos]
          exact HEq.rfl
      · intro e he hne
        rcases Finset.mem_filter.mp he with ⟨heZ, hlcm⟩
        have hePos : 0 < e := (Finset.mem_Ioc.mp heZ).1
        have hmuE : ArithmeticFunction.moebius e ≠ 0 := by
          intro hzero
          apply hne
          simp [moebiusReal, hzero]
        have heSq := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmuE
        have hgPos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e hdPos
        have hbPos : 0 < e / Nat.gcd d e :=
          Nat.div_pos (Nat.le_of_dvd hePos (Nat.gcd_dvd_right d e)) hgPos
        have hbCop : Nat.Coprime (e / Nat.gcd d e) d := by
          simpa only [Nat.gcd_comm] using
            Nat.coprime_div_gcd_of_squarefree heSq hdPos.ne'
        have heEq : e = Nat.gcd d e * (e / Nat.gcd d e) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)).symm
        calc
          moebiusReal d * moebiusReal e / (Nat.lcm d e : ℝ) =
              moebiusReal d * moebiusReal (Nat.gcd d e * (e / Nat.gcd d e)) /
                (Nat.lcm d (Nat.gcd d e * (e / Nat.gcd d e)) : ℝ) := by
                  rw [← heEq]
          _ = _ := moebius_mul_moebius_div_lcm_eq_of_dvd_of_coprime hdPos hbPos
            (Nat.gcd_dvd_left d e) hbCop
    rw [hreindex]
    unfold moebiusLcmFiberIndices
    change |∑ x ∈ d.divisors.sigma (fun g =>
      (positiveNaturalsUpTo (min (Z / g) (B / d))).filter
        (fun b => Nat.Coprime b d)),
      (fun g b => (moebiusReal d * moebiusReal g / (d : ℝ)) *
        (moebiusReal b / (b : ℝ))) x.1 x.2| ≤ _
    rw [← Finset.sum_sigma' d.divisors
      (fun g => (positiveNaturalsUpTo (min (Z / g) (B / d))).filter
        (fun b => Nat.Coprime b d))
      (fun g b => (moebiusReal d * moebiusReal g / (d : ℝ)) *
        (moebiusReal b / (b : ℝ)))]
    simp_rw [← Finset.mul_sum]
    calc
      |∑ g ∈ d.divisors, (moebiusReal d * moebiusReal g / (d : ℝ)) *
          ∑ b ∈ (positiveNaturalsUpTo (min (Z / g) (B / d))).filter
            (fun b => Nat.Coprime b d), moebiusReal b / (b : ℝ)| ≤
          ∑ g ∈ d.divisors, (moebiusReal d) ^ 2 / (d : ℝ) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            apply Finset.sum_le_sum
            intro g hgMem
            have hgSq := hdSq.squarefree_of_dvd
              (Nat.dvd_of_mem_divisors hgMem)
            have hdMu : (moebiusReal d) ^ 2 = 1 := by
              exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hdSq
            have hgMu : (moebiusReal g) ^ 2 = 1 := by
              exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hgSq
            have habs : |moebiusReal d * moebiusReal g / (d : ℝ)| =
                (moebiusReal d) ^ 2 / (d : ℝ) := by
              rw [abs_div, abs_mul, abs_moebiusReal_eq_sq, abs_moebiusReal_eq_sq,
                abs_of_pos (by exact_mod_cast hdPos), hdMu, hgMu]
              ring
            rw [abs_mul, habs]
            exact mul_le_of_le_one_right (by positivity)
              (abs_sum_moebius_div_coprime_le_one d
                (min (Z / g) (B / d)))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · simp [moebiusReal, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hdSq]

theorem abs_sum_moebius_mul_moebius_div_lcm_le_four_ninths
    {Z B : ℕ} (hZ : 1 ≤ Z) :
    |∑ d ∈ Finset.Ioc 0 Z,
      ∑ e ∈ (Finset.Ioc 0 Z).filter
        (fun e => Nat.lcm d e ≤ B),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ((ArithmeticFunction.moebius e : ℤ) : ℝ) /
            (Nat.lcm d e : ℝ)| ≤
      (4 / 9 : ℝ) * (Real.log (Z : ℝ) + 3) ^ 2 := by
  refine le_trans ?_ (sum_sq_moebius_mul_card_divisors_div_le_four_ninths hZ)
  rw [← Real.norm_eq_abs]
  apply norm_sum_le_of_le
  intro d hd
  simpa only [Real.norm_eq_abs, positiveNaturalsUpTo, moebiusReal] using
    (abs_sum_moebius_mul_moebius_div_lcm_fiber_le (B := B) hd)

theorem card_multiples_Ioc_eq_sub
    {a b p : ℕ} (hab : a ≤ b) :
    ((Finset.Ioc a b).filter (fun n => p ∣ n)).card = b / p - a / p := by
  let lower := (Finset.Ioc 0 a).filter (fun n => p ∣ n)
  let upper := (Finset.Ioc 0 b).filter (fun n => p ∣ n)
  have hsubset : lower ⊆ upper := by
    intro n hn
    simp only [lower, upper, Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    omega
  have heq :
      (Finset.Ioc a b).filter (fun n => p ∣ n) = upper \ lower := by
    ext n
    simp only [lower, upper, Finset.mem_filter, Finset.mem_Ioc,
      Finset.mem_sdiff]
    omega
  rw [heq, Finset.card_sdiff_of_subset hsubset]
  simp only [lower, upper, Nat.Ioc_filter_dvd_card_eq_div]

theorem abs_cast_card_multiples_real_dyadic_sub_le_one
    {N : ℝ} (hN : 0 ≤ N) {p : ℕ} (hp : 0 < p) :
    |((((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
      (fun n => p ∣ n)).card : ℕ) : ℝ) - N / (p : ℝ)| ≤ 1 := by
  have hTwoN : N ≤ 2 * N := by linarith
  have hfloor : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_mono hTwoN
  rw [card_multiples_Ioc_eq_sub hfloor]
  have hpReal : (0 : ℝ) < p := by exact_mod_cast hp
  have hdiv : N / (p : ℝ) ≤ 2 * N / (p : ℝ) :=
    (div_le_div_iff_of_pos_right hpReal).2 hTwoN
  have hfloorDiv : ⌊N / (p : ℝ)⌋₊ ≤ ⌊2 * N / (p : ℝ)⌋₊ :=
    Nat.floor_mono hdiv
  rw [← Nat.floor_div_natCast, ← Nat.floor_div_natCast,
    Nat.cast_sub hfloorDiv]
  have hNdiv : 0 ≤ N / (p : ℝ) := div_nonneg hN hpReal.le
  have hTwoNdiv : 0 ≤ 2 * N / (p : ℝ) := by positivity
  have hfloorN := Nat.floor_le hNdiv
  have hfloorTwoN := Nat.floor_le hTwoNdiv
  have hceilN := Nat.lt_floor_add_one (N / (p : ℝ))
  have hceilTwoN := Nat.lt_floor_add_one (2 * N / (p : ℝ))
  have hdouble : 2 * N / (p : ℝ) = 2 * (N / (p : ℝ)) := by ring
  rw [abs_le]
  constructor <;> nlinarith

theorem vaughanFourthCoefficient_eq_sum_filter_dvd
    {V : ℝ} (hV : 0 ≤ V) {n : ℕ} (hn : 0 < n) :
    vaughanFourthCoefficient V n =
      ∑ d ∈ (positiveNaturalsUpTo ⌊V⌋₊).filter (fun d => d ∣ n), moebiusReal d := by
  unfold vaughanFourthCoefficient positiveNaturalsUpTo
  apply Finset.sum_congr
  · ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hdn, -⟩, hdV⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdn hn, Nat.le_floor hdV⟩, hdn⟩
    · rintro ⟨⟨hdPos, hdV⟩, hdn⟩
      exact ⟨⟨hdn, hn.ne'⟩,
        (Nat.cast_le.mpr hdV).trans (Nat.floor_le hV)⟩
  · intro d hd
    rfl

theorem sum_sq_divisor_filter_eq_pair_count (D I : Finset ℕ) :
    (∑ n ∈ I, (∑ d ∈ D.filter (fun d => d ∣ n), moebiusReal d) ^ 2) =
      ∑ d ∈ D, ∑ e ∈ D, moebiusReal d * moebiusReal e *
        (((I.filter (fun n => Nat.lcm d e ∣ n)).card : ℕ) : ℝ) := by
  have hexpand (n : ℕ) :
      (∑ d ∈ D.filter (fun d => d ∣ n), moebiusReal d) ^ 2 =
        ∑ d ∈ D, ∑ e ∈ D,
          if d ∣ n ∧ e ∣ n then moebiusReal d * moebiusReal e else 0 := by
    rw [pow_two, Finset.sum_mul_sum]
    calc
      (∑ d ∈ D.filter (fun d => d ∣ n),
        ∑ e ∈ D.filter (fun e => e ∣ n), moebiusReal d * moebiusReal e) =
          ∑ d ∈ D, if d ∣ n then
            ∑ e ∈ D.filter (fun e => e ∣ n), moebiusReal d * moebiusReal e else 0 := by
              rw [← Finset.sum_filter]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d hd
        by_cases hdn : d ∣ n
        · rw [if_pos hdn, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro e he
          by_cases hen : e ∣ n <;> simp [hdn, hen]
        · simp [hdn]
  simp_rw [hexpand]
  calc
    (∑ n ∈ I, ∑ d ∈ D, ∑ e ∈ D,
      if d ∣ n ∧ e ∣ n then moebiusReal d * moebiusReal e else 0) =
      ∑ d ∈ D, ∑ e ∈ D, ∑ n ∈ I,
        if d ∣ n ∧ e ∣ n then moebiusReal d * moebiusReal e else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro d hd
          rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      calc
        (∑ n ∈ I, if d ∣ n ∧ e ∣ n then moebiusReal d * moebiusReal e else 0) =
            ∑ n ∈ I.filter (fun n => Nat.lcm d e ∣ n),
              moebiusReal d * moebiusReal e := by
                rw [Finset.sum_filter]
                apply Finset.sum_congr rfl
                intro n hn
                simp only [Nat.lcm_dvd_iff]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem sum_pair_count_eq_filter_lcm (Z A B : ℕ) :
    (∑ d ∈ positiveNaturalsUpTo Z, ∑ e ∈ positiveNaturalsUpTo Z,
      moebiusReal d * moebiusReal e *
        ((((Finset.Ioc A B).filter
          (fun n => Nat.lcm d e ∣ n)).card : ℕ) : ℝ)) =
      ∑ d ∈ positiveNaturalsUpTo Z,
        ∑ e ∈ (positiveNaturalsUpTo Z).filter (fun e => Nat.lcm d e ≤ B),
          moebiusReal d * moebiusReal e *
            ((((Finset.Ioc A B).filter
              (fun n => Nat.lcm d e ∣ n)).card : ℕ) : ℝ) := by
  apply Finset.sum_congr rfl
  intro d hd
  symm
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hle : Nat.lcm d e ≤ B
  · simp [hle]
  · rw [if_neg hle]
    have hempty :
        (Finset.Ioc A B).filter (fun n => Nat.lcm d e ∣ n) = ∅ := by
      apply Finset.filter_false_of_mem
      intro n hnI hdiv
      have hnPos : 0 < n :=
        (Nat.zero_le A).trans_lt (Finset.mem_Ioc.mp hnI).1
      exact hle ((Nat.le_of_dvd hnPos hdiv).trans
        (Finset.mem_Ioc.mp hnI).2)
    simp [hempty]

theorem pair_count_sum_le_main_add_mass
    {N : ℝ} (hN : 0 ≤ N) (Z : ℕ) :
    (∑ d ∈ positiveNaturalsUpTo Z,
      ∑ e ∈ (positiveNaturalsUpTo Z).filter
        (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
        moebiusReal d * moebiusReal e *
          ((((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
            (fun n => Nat.lcm d e ∣ n)).card : ℕ) : ℝ)) ≤
      N * |∑ d ∈ positiveNaturalsUpTo Z,
        ∑ e ∈ (positiveNaturalsUpTo Z).filter
          (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
          moebiusReal d * moebiusReal e / (Nat.lcm d e : ℝ)| +
        ∑ d ∈ positiveNaturalsUpTo Z,
          ∑ e ∈ (positiveNaturalsUpTo Z).filter
            (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
            (moebiusReal d) ^ 2 * (moebiusReal e) ^ 2 := by
  let count : ℕ → ℕ → ℝ := fun d e =>
    ((((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
      (fun n => Nat.lcm d e ∣ n)).card : ℕ) : ℝ)
  let main : ℝ := ∑ d ∈ positiveNaturalsUpTo Z,
    ∑ e ∈ (positiveNaturalsUpTo Z).filter
      (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
      moebiusReal d * moebiusReal e / (Nat.lcm d e : ℝ)
  let error : ℝ := ∑ d ∈ positiveNaturalsUpTo Z,
    ∑ e ∈ (positiveNaturalsUpTo Z).filter
      (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
      moebiusReal d * moebiusReal e * (count d e - N / (Nat.lcm d e : ℝ))
  have hdecomp :
      (∑ d ∈ positiveNaturalsUpTo Z,
        ∑ e ∈ (positiveNaturalsUpTo Z).filter
          (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
          moebiusReal d * moebiusReal e * count d e) = N * main + error := by
    dsimp only [main, error]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    ring
  have herror :
      |error| ≤ ∑ d ∈ positiveNaturalsUpTo Z,
        ∑ e ∈ (positiveNaturalsUpTo Z).filter
          (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
          (moebiusReal d) ^ 2 * (moebiusReal e) ^ 2 := by
    dsimp only [error]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro d hd
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro e he
    have hdPos : 0 < d := (Finset.mem_Ioc.mp hd).1
    have hePos : 0 < e :=
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1
    have hlcmPos : 0 < Nat.lcm d e := Nat.lcm_pos hdPos hePos
    have hcount := abs_cast_card_multiples_real_dyadic_sub_le_one hN hlcmPos
    change |moebiusReal d * moebiusReal e *
      (count d e - N / (Nat.lcm d e : ℝ))| ≤ _
    rw [abs_mul, abs_mul, abs_moebiusReal_eq_sq, abs_moebiusReal_eq_sq]
    exact mul_le_of_le_one_right
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hcount
  change (∑ d ∈ positiveNaturalsUpTo Z,
    ∑ e ∈ (positiveNaturalsUpTo Z).filter
      (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
      moebiusReal d * moebiusReal e * count d e) ≤ _
  rw [hdecomp]
  calc
    N * main + error ≤ |N * main + error| := le_abs_self _
    _ ≤ |N * main| + |error| := abs_add_le _ _
    _ = N * |main| + |error| := by rw [abs_mul, abs_of_nonneg hN]
    _ ≤ N * |main| +
        ∑ d ∈ positiveNaturalsUpTo Z,
          ∑ e ∈ (positiveNaturalsUpTo Z).filter
            (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
            (moebiusReal d) ^ 2 * (moebiusReal e) ^ 2 :=
      add_le_add le_rfl herror

theorem sum_sq_vaughanFourthCoefficient_dyadic_le
    {N V : ℝ} (hN : 1 ≤ N) (hV : 1 ≤ V) :
    (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
      (vaughanFourthCoefficient V n) ^ 2) ≤
      (4 / 3 : ℝ) * N * (Real.log V + 3) ^ 2 := by
  have hNNonneg : 0 ≤ N := zero_le_one.trans hN
  have hVNonneg : 0 ≤ V := zero_le_one.trans hV
  have hFloorV : 1 ≤ ⌊V⌋₊ := (Nat.one_le_floor_iff V).2 hV
  have hExpanded :
      (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        (vaughanFourthCoefficient V n) ^ 2) =
        ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          (∑ d ∈ (positiveNaturalsUpTo ⌊V⌋₊).filter (fun d => d ∣ n),
            moebiusReal d) ^ 2 := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [vaughanFourthCoefficient_eq_sum_filter_dvd hVNonneg
      ((Nat.zero_le ⌊N⌋₊).trans_lt (Finset.mem_Ioc.mp hn).1)]
  have hMain := abs_sum_moebius_mul_moebius_div_lcm_le_four_ninths
    (Z := ⌊V⌋₊) (B := ⌊2 * N⌋₊) hFloorV
  have hMass := sum_sq_moebius_pair_lcm_le
    (Z := ⌊V⌋₊) (B := ⌊2 * N⌋₊) hFloorV
  have hFloorTwoN : ((⌊2 * N⌋₊ : ℕ) : ℝ) ≤ 2 * N :=
    Nat.floor_le (mul_nonneg (by norm_num) hNNonneg)
  have hFloorVCast : ((⌊V⌋₊ : ℕ) : ℝ) ≤ V := Nat.floor_le hVNonneg
  have hFloorVPositive : (0 : ℝ) < (⌊V⌋₊ : ℕ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hFloorV)
  have hVPositive : 0 < V := zero_lt_one.trans_le hV
  have hLogLe : Real.log (⌊V⌋₊ : ℕ) ≤ Real.log V :=
    Real.strictMonoOn_log.monotoneOn
      hFloorVPositive hVPositive hFloorVCast
  have hLogFloorNonneg : 0 ≤ Real.log (⌊V⌋₊ : ℕ) :=
    Real.log_nonneg (by exact_mod_cast hFloorV)
  have hLogVNonneg : 0 ≤ Real.log V := Real.log_nonneg hV
  have hSquareLog :
      (Real.log (⌊V⌋₊ : ℕ) + 3) ^ 2 ≤ (Real.log V + 3) ^ 2 := by
    have hDiff : 0 ≤ (Real.log V + 3) -
        (Real.log (⌊V⌋₊ : ℕ) + 3) := sub_nonneg.mpr (by linarith)
    have hSum : 0 ≤ (Real.log V + 3) +
        (Real.log (⌊V⌋₊ : ℕ) + 3) := by linarith
    nlinarith [mul_nonneg hDiff hSum]
  calc
    (∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        (vaughanFourthCoefficient V n) ^ 2) =
        ∑ d ∈ positiveNaturalsUpTo ⌊V⌋₊,
          ∑ e ∈ (positiveNaturalsUpTo ⌊V⌋₊).filter
            (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
            moebiusReal d * moebiusReal e *
              ((((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
                (fun n => Nat.lcm d e ∣ n)).card : ℕ) : ℝ) := by
      rw [hExpanded,
        sum_sq_divisor_filter_eq_pair_count,
        sum_pair_count_eq_filter_lcm]
    _ ≤ N * |∑ d ∈ positiveNaturalsUpTo ⌊V⌋₊,
          ∑ e ∈ (positiveNaturalsUpTo ⌊V⌋₊).filter
            (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
            moebiusReal d * moebiusReal e / (Nat.lcm d e : ℝ)| +
        ∑ d ∈ positiveNaturalsUpTo ⌊V⌋₊,
          ∑ e ∈ (positiveNaturalsUpTo ⌊V⌋₊).filter
            (fun e => Nat.lcm d e ≤ ⌊2 * N⌋₊),
            (moebiusReal d) ^ 2 * (moebiusReal e) ^ 2 :=
      pair_count_sum_le_main_add_mass hNNonneg ⌊V⌋₊
    _ ≤ N * ((4 / 9 : ℝ) *
          (Real.log (⌊V⌋₊ : ℕ) + 3) ^ 2) +
        (⌊2 * N⌋₊ : ℕ) *
          ((2 / 3 : ℝ) * (Real.log (⌊V⌋₊ : ℕ) + 3)) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hMain hNNonneg) hMass
    _ ≤ N * ((4 / 9 : ℝ) *
          (Real.log (⌊V⌋₊ : ℕ) + 3) ^ 2) +
        (2 * N) *
          ((2 / 3 : ℝ) * (Real.log (⌊V⌋₊ : ℕ) + 3)) ^ 2 :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hFloorTwoN (sq_nonneg _))
    _ = (4 / 3 : ℝ) * N *
        (Real.log (⌊V⌋₊ : ℕ) + 3) ^ 2 := by ring
    _ ≤ (4 / 3 : ℝ) * N * (Real.log V + 3) ^ 2 :=
      mul_le_mul_of_nonneg_left hSquareLog
        (mul_nonneg (by norm_num) hNNonneg)

theorem sum_sq_vaughanFourthCoefficient_prefix_le
    {V : ℝ} (hV : 1 ≤ V) (X : ℕ) :
    (∑ n ∈ Finset.Ioc 0 X,
      (vaughanFourthCoefficient V n) ^ 2) ≤
      (4 / 3 : ℝ) * (X : ℝ) * (Real.log V + 3) ^ 2 := by
  induction X using Nat.strong_induction_on with
  | h X ih =>
      by_cases hXZero : X = 0
      · subst X
        simp
      by_cases hXOne : X = 1
      · subst X
        have hLog : 0 ≤ Real.log V := Real.log_nonneg hV
        have hCoefficient : vaughanFourthCoefficient V 1 = 1 := by
          unfold vaughanFourthCoefficient
          rw [Nat.divisors_one]
          have hFilter :
              ({1} : Finset ℕ).filter (fun d : ℕ => (d : ℝ) ≤ V) = {1} := by
            apply Finset.filter_eq_self.mpr
            intro d hd
            simp only [Finset.mem_singleton] at hd
            subst d
            simpa only [Nat.cast_one] using hV
          rw [hFilter]
          simp
        norm_num [hCoefficient]
        nlinarith [sq_nonneg (Real.log V)]
      have hXTwo : 2 ≤ X := by omega
      have hHalfLt : X / 2 < X :=
        Nat.div_lt_self (Nat.zero_lt_of_lt hXTwo) (Nat.le_refl 2)
      have hLower := ih (X / 2) hHalfLt
      have hHalfReal : (1 : ℝ) ≤ (X : ℝ) / 2 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
        exact_mod_cast hXTwo
      have hUpper := sum_sq_vaughanFourthCoefficient_dyadic_le
        (N := (X : ℝ) / 2) (V := V) hHalfReal hV
      have hFloorHalf : ⌊(X : ℝ) / 2⌋₊ = X / 2 := by
        simpa using (Nat.floor_div_natCast (K := ℝ) (X : ℝ) 2)
      have hTwiceHalf : (2 : ℝ) * ((X : ℝ) / 2) = X := by ring
      rw [hFloorHalf, hTwiceHalf, Nat.floor_natCast] at hUpper
      have hHalfLe : X / 2 ≤ X := Nat.div_le_self X 2
      have hDisjoint :
          Disjoint (Finset.Ioc 0 (X / 2)) (Finset.Ioc (X / 2) X) :=
        Finset.Ioc_disjoint_Ioc_of_le le_rfl
      have hSplit :
          (∑ n ∈ Finset.Ioc 0 X,
            (vaughanFourthCoefficient V n) ^ 2) =
            (∑ n ∈ Finset.Ioc 0 (X / 2),
              (vaughanFourthCoefficient V n) ^ 2) +
            ∑ n ∈ Finset.Ioc (X / 2) X,
              (vaughanFourthCoefficient V n) ^ 2 := by
        rw [← Finset.sum_union hDisjoint,
          Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hHalfLe]
      have hLength :
          ((X / 2 : ℕ) : ℝ) + (X : ℝ) / 2 ≤ (X : ℝ) := by
        have hFloorLe : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 :=
          Nat.cast_div_le
        linarith
      have hFactorNonneg :
          0 ≤ (4 / 3 : ℝ) * (Real.log V + 3) ^ 2 :=
        mul_nonneg (by norm_num) (sq_nonneg _)
      rw [hSplit]
      calc
        (∑ n ∈ Finset.Ioc 0 (X / 2),
            (vaughanFourthCoefficient V n) ^ 2) +
            ∑ n ∈ Finset.Ioc (X / 2) X,
              (vaughanFourthCoefficient V n) ^ 2 ≤
            (4 / 3 : ℝ) * ((X / 2 : ℕ) : ℝ) *
                (Real.log V + 3) ^ 2 +
              (4 / 3 : ℝ) * ((X : ℝ) / 2) *
                (Real.log V + 3) ^ 2 := add_le_add hLower hUpper
        _ = ((4 / 3 : ℝ) * (Real.log V + 3) ^ 2) *
              (((X / 2 : ℕ) : ℝ) + (X : ℝ) / 2) := by ring
        _ ≤ ((4 / 3 : ℝ) * (Real.log V + 3) ^ 2) * (X : ℝ) :=
          mul_le_mul_of_nonneg_left hLength hFactorNonneg
        _ = (4 / 3 : ℝ) * (X : ℝ) * (Real.log V + 3) ^ 2 := by ring

theorem sum_norm_sq_vaughanFourthCoefficient_Ioc_le
    {V : ℝ} {x M : ℕ} (hV : 1 ≤ V) (hM : 0 < M) :
    (∑ k ∈ (Finset.Ioc 0 (x / M)).filter
      (fun k : ℕ => V < (k : ℝ)),
      ‖(vaughanFourthCoefficient V k : ℂ)‖ ^ 2) ≤
      4 * (x : ℝ) / (3 * (M : ℝ)) *
        (Real.log (Real.exp 3 * V)) ^ 2 := by
  have hSubset :
      (Finset.Ioc 0 (x / M)).filter (fun k : ℕ => V < (k : ℝ)) ⊆
        Finset.Ioc 0 (x / M) := Finset.filter_subset _ _
  have hPrefix := sum_sq_vaughanFourthCoefficient_prefix_le hV (x / M)
  have hRestricted :
      (∑ k ∈ (Finset.Ioc 0 (x / M)).filter
          (fun k : ℕ => V < (k : ℝ)),
          ‖(vaughanFourthCoefficient V k : ℂ)‖ ^ 2) ≤
        ∑ k ∈ Finset.Ioc 0 (x / M),
          (vaughanFourthCoefficient V k) ^ 2 := by
    calc
      (∑ k ∈ (Finset.Ioc 0 (x / M)).filter
          (fun k : ℕ => V < (k : ℝ)),
          ‖(vaughanFourthCoefficient V k : ℂ)‖ ^ 2) =
          ∑ k ∈ (Finset.Ioc 0 (x / M)).filter
            (fun k : ℕ => V < (k : ℝ)),
            (vaughanFourthCoefficient V k) ^ 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ k ∈ Finset.Ioc 0 (x / M),
            (vaughanFourthCoefficient V k) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hSubset
        intro k hk hNot
        exact sq_nonneg _
  have hQuotient :
      (((x / M : ℕ) : ℝ)) ≤ (x : ℝ) / (M : ℝ) :=
    Nat.cast_div_le
  have hFactorNonneg :
      0 ≤ (4 / 3 : ℝ) * (Real.log V + 3) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have hLog : Real.log (Real.exp 3 * V) = Real.log V + 3 := by
    rw [Real.log_mul (Real.exp_ne_zero 3) (ne_of_gt (zero_lt_one.trans_le hV)),
      Real.log_exp]
    ring
  calc
    (∑ k ∈ (Finset.Ioc 0 (x / M)).filter
        (fun k : ℕ => V < (k : ℝ)),
        ‖(vaughanFourthCoefficient V k : ℂ)‖ ^ 2) ≤
        ∑ k ∈ Finset.Ioc 0 (x / M),
          (vaughanFourthCoefficient V k) ^ 2 := hRestricted
    _ ≤ (4 / 3 : ℝ) * (((x / M : ℕ) : ℝ)) *
          (Real.log V + 3) ^ 2 := hPrefix
    _ = ((4 / 3 : ℝ) * (Real.log V + 3) ^ 2) *
          (((x / M : ℕ) : ℝ)) := by ring
    _ ≤ ((4 / 3 : ℝ) * (Real.log V + 3) ^ 2) *
          ((x : ℝ) / (M : ℝ)) :=
      mul_le_mul_of_nonneg_left hQuotient hFactorNonneg
    _ = 4 * (x : ℝ) / (3 * (M : ℝ)) *
          (Real.log (Real.exp 3 * V)) ^ 2 := by
      rw [hLog]
      have hMReal : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      field_simp [hMReal]

theorem sqrt_sum_norm_sq_vaughanFourthCoefficient_dyadic_le
    {V : ℝ} {x alpha : ℕ} (hV : 1 ≤ V) :
    Real.sqrt (∑ k ∈ vaughanFourthDyadicKIndices V x alpha,
      ‖(vaughanFourthCoefficient V k : ℂ)‖ ^ 2) ≤
      2 / Real.sqrt 3 *
        Real.sqrt ((x : ℝ) / ((2 ^ alpha : ℕ) : ℝ)) *
        Real.log (Real.exp 3 * V) := by
  let M : ℕ := 2 ^ alpha
  have hM : 0 < M := by positivity
  have henergy := sum_norm_sq_vaughanFourthCoefficient_Ioc_le
    (V := V) (x := x) (M := M) hV hM
  have hLog : 0 ≤ Real.log (Real.exp 3 * V) := by
    apply Real.log_nonneg
    have hExp : 1 ≤ Real.exp (3 : ℝ) :=
      (Real.one_le_exp_iff).2 (by norm_num)
    nlinarith [mul_pos (Real.exp_pos 3) (zero_lt_one.trans_le hV)]
  have hBase : 0 ≤ 4 * (x : ℝ) / (3 * (M : ℝ)) := by positivity
  have hSqrt := Real.sqrt_le_sqrt henergy
  have hBaseEq :
      4 * (x : ℝ) / (3 * (M : ℝ)) =
        (4 / 3 : ℝ) * ((x : ℝ) / (M : ℝ)) := by ring
  have hSqrtFourThirds :
      Real.sqrt (4 / 3 : ℝ) = 2 / Real.sqrt 3 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4)]
    have hSqrtFour : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hSqrtFour]
  rw [Real.sqrt_mul hBase, Real.sqrt_sq hLog, hBaseEq,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 3),
    hSqrtFourThirds] at hSqrt
  simpa only [vaughanFourthDyadicKIndices, M] using hSqrt

end PrimeGap186
