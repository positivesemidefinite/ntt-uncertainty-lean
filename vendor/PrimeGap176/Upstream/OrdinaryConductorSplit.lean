/-
Adapted from OpenAI, PrimeGaps186 (Apache-2.0), commit 61340d0.
See LICENSE-Apache-2.0.txt and NOTICE-PrimeGaps186.md.
Ported selected declarations to Mathlib v4.32.1.
-/
import PrimeGap176.Upstream.OrdinaryPrimeInterval

/-! The conductor decomposition for maximal von Mangoldt progression discrepancies. -/

noncomputable section
namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise ArithmeticFunction.vonMangoldt
open MeasureTheory AddChar Filter Metric


noncomputable def twistedChebyshevSum
    (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 x,
    χ n * (ArithmeticFunction.vonMangoldt n : ℂ)

noncomputable def coprimeTwistedChebyshevSum
    (x q r : ℕ) (χ : DirichletCharacter ℂ r) : ℂ :=
  ∑ n ∈ Finset.Icc 1 x with Nat.Coprime n q,
    χ n * (ArithmeticFunction.vonMangoldt n : ℂ)

theorem dirichletCharacter_eq_primitiveCharacter_of_coprime
    {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ}
    (hn : Nat.Coprime n q) :
    χ n = χ.primitiveCharacter n := by
  have hi : IsCoprime (n : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hn
  have h := χ.primitiveCharacter_apply_of_isCoprime hi
  simpa using h.symm

theorem twistedChebyshevSum_eq_coprime_add_nonCoprime
    (x q r : ℕ) (χ : DirichletCharacter ℂ r) :
    twistedChebyshevSum x r χ =
      coprimeTwistedChebyshevSum x q r χ +
        ∑ n ∈ Finset.Icc 1 x with ¬Nat.Coprime n q,
          χ n * (ArithmeticFunction.vonMangoldt n : ℂ) := by
  rw [twistedChebyshevSum, coprimeTwistedChebyshevSum]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem nonCoprimeTwistedChebyshevSum_eq_zero
    (x q : ℕ) (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ Finset.Icc 1 x with ¬Nat.Coprime n q,
      χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  have hn_not_coprime : ¬Nat.Coprime n q := (Finset.mem_filter.mp hn).2
  have hn_nonunit : ¬IsUnit (n : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact hn_not_coprime
  rw [MulChar.map_nonunit χ hn_nonunit, zero_mul]

theorem twistedChebyshevSum_eq_coprime
    (x q : ℕ) (χ : DirichletCharacter ℂ q) :
    twistedChebyshevSum x q χ = coprimeTwistedChebyshevSum x q q χ := by
  rw [twistedChebyshevSum_eq_coprime_add_nonCoprime,
    nonCoprimeTwistedChebyshevSum_eq_zero, add_zero]

theorem coprimeTwistedChebyshevSum_eq_primitive
    {x q : ℕ} (χ : DirichletCharacter ℂ q) :
    coprimeTwistedChebyshevSum x q q χ =
      coprimeTwistedChebyshevSum x q χ.conductor χ.primitiveCharacter := by
  unfold coprimeTwistedChebyshevSum
  apply Finset.sum_congr rfl
  intro n hn
  have hn_coprime : Nat.Coprime n q := (Finset.mem_filter.mp hn).2
  rw [dirichletCharacter_eq_primitiveCharacter_of_coprime χ hn_coprime]

theorem primitiveTwistedChebyshevSum_eq_add_correction
    (x q : ℕ) (χ : DirichletCharacter ℂ q) :
    twistedChebyshevSum x χ.conductor χ.primitiveCharacter =
      twistedChebyshevSum x q χ +
        ∑ n ∈ Finset.Icc 1 x with ¬Nat.Coprime n q,
          χ.primitiveCharacter n *
            (ArithmeticFunction.vonMangoldt n : ℂ) := by
  rw [twistedChebyshevSum_eq_coprime_add_nonCoprime]
  rw [← coprimeTwistedChebyshevSum_eq_primitive χ]
  rw [← twistedChebyshevSum_eq_coprime]

noncomputable def primePowerCorrectionSum
    (x q r : ℕ) (χ : DirichletCharacter ℂ r) : ℂ :=
  ∑ n ∈ Finset.Icc 1 x with IsPrimePow n ∧ ¬Nat.Coprime n q,
    χ n * (Real.log (n.minFac : ℝ) : ℂ)

theorem nonCoprimeTwistedChebyshevSum_eq_primePowerCorrectionSum
    (x q r : ℕ) (χ : DirichletCharacter ℂ r) :
    (∑ n ∈ Finset.Icc 1 x with ¬Nat.Coprime n q,
      χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) =
      primePowerCorrectionSum x q r χ := by
  unfold primePowerCorrectionSum
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hpp : IsPrimePow n
  · simp only [ArithmeticFunction.vonMangoldt_apply, if_pos hpp]
    by_cases hcop : Nat.Coprime n q
    · simp [hcop, hpp]
    · simp [hcop, hpp]
  · simp only [ArithmeticFunction.vonMangoldt_apply, if_neg hpp]
    simp [hpp]

theorem minFac_dvd_of_isPrimePow_not_coprime
    {n q : ℕ} (hn : IsPrimePow n) (hnot : ¬Nat.Coprime n q) :
    n.minFac ∣ q := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
  have hnotp : ¬Nat.Coprime p q := by
    intro hcp
    apply hnot
    exact (Nat.coprime_pow_left_iff hk p q).2 hcp
  have hpdvd : p ∣ q := by
    by_contra hpdvd
    exact hnotp (hp.coprime_iff_not_dvd.mpr hpdvd)
  rw [hp.pow_minFac hk.ne']
  exact hpdvd

theorem not_coprime_iff_minFac_dvd_of_isPrimePow
    {n q : ℕ} (hn : IsPrimePow n) :
    ¬Nat.Coprime n q ↔ n.minFac ∣ q := by
  constructor
  · exact minFac_dvd_of_isPrimePow_not_coprime hn
  · intro hdiv hcop
    have hmin_coprime : Nat.Coprime n.minFac q :=
      hcop.coprime_dvd_left (Nat.minFac_dvd n)
    exact (Nat.minFac_prime hn.ne_one).coprime_iff_not_dvd.mp hmin_coprime hdiv

theorem primitiveTwistedChebyshevSum_eq_add_primePowerCorrection
    (x q : ℕ) (χ : DirichletCharacter ℂ q) :
    twistedChebyshevSum x χ.conductor χ.primitiveCharacter =
      twistedChebyshevSum x q χ +
        primePowerCorrectionSum x q χ.conductor χ.primitiveCharacter := by
  rw [primitiveTwistedChebyshevSum_eq_add_correction]
  rw [nonCoprimeTwistedChebyshevSum_eq_primePowerCorrectionSum]

noncomputable def centeredTwistedChebyshevSum
    (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  letI : DecidableEq (DirichletCharacter ℂ q) := Classical.decEq _
  twistedChebyshevSum x q χ -
    if χ = 1 then (Chebyshev.psi (x : ℝ) : ℂ) else 0

theorem centeredTwistedChebyshevSum_one (x : ℕ) :
    centeredTwistedChebyshevSum x 1
      (1 : DirichletCharacter ℂ 1) = 0 := by
  rw [centeredTwistedChebyshevSum, if_pos rfl, sub_eq_zero]
  rw [twistedChebyshevSum, Chebyshev.psi, Nat.floor_natCast]
  have hinterval : Finset.Icc 1 x = Finset.Ioc 0 x := by
    simpa using Finset.Icc_succ_left_eq_Ioc 0 x
  rw [hinterval]
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hu : IsUnit (n : ZMod 1) :=
    ⟨1, Subsingleton.elim _ _⟩
  rw [MulChar.one_apply hu]
  simp

noncomputable def primePowerCorrectionMass (x q : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x with IsPrimePow n ∧ ¬Nat.Coprime n q,
    Real.log (n.minFac : ℝ)

def primePowerCorrectionPairs (x q : ℕ) : Finset (ℕ × ℕ) :=
  (q.primeFactors ×ˢ Finset.Icc 1 x).filter fun pk => pk.1 ^ pk.2 ≤ x

theorem primePowerCorrectionMass_eq_pair_sum
    {x q : ℕ} (hq : q ≠ 0) :
    primePowerCorrectionMass x q =
      ∑ pk ∈ primePowerCorrectionPairs x q,
        Real.log (pk.1 : ℝ) := by
  rw [primePowerCorrectionMass, primePowerCorrectionPairs]
  apply Finset.sum_bij
      (fun n _ => (n.minFac, n.factorization n.minFac))
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnx, hpp, hncop⟩
    have hnx_bounds : 1 ≤ n ∧ n ≤ x := Finset.mem_Icc.mp hnx
    have hp : Nat.Prime n.minFac := Nat.minFac_prime hpp.ne_one
    have hk : 0 < n.factorization n.minFac := by
      rw [pos_iff_ne_zero]
      intro hkzero
      apply hpp.ne_one
      simpa [hkzero] using hpp.minFac_pow_factorization_eq.symm
    have hpow := hpp.minFac_pow_factorization_eq
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨Nat.mem_primeFactors.mpr
        ⟨hp, minFac_dvd_of_isPrimePow_not_coprime hpp hncop, hq⟩,
      Finset.mem_Icc.mpr
        ⟨hk, (Nat.lt_pow_self hp.one_lt).le.trans
          (hpow.trans_le hnx_bounds.2)⟩⟩,
      hpow.trans_le hnx_bounds.2⟩
  · intro n₁ hn₁ n₂ hn₂ hpair
    have hpp₁ : IsPrimePow n₁ := (Finset.mem_filter.mp hn₁).2.1
    have hpp₂ : IsPrimePow n₂ := (Finset.mem_filter.mp hn₂).2.1
    have hpow₁ := hpp₁.minFac_pow_factorization_eq
    have hpow₂ := hpp₂.minFac_pow_factorization_eq
    calc
      n₁ = n₁.minFac ^ n₁.factorization n₁.minFac := hpow₁.symm
      _ = n₂.minFac ^ n₂.factorization n₂.minFac :=
        congrArg (fun z : ℕ × ℕ => z.1 ^ z.2) hpair
      _ = n₂ := hpow₂
  · rintro ⟨p, k⟩ hpk
    rcases Finset.mem_filter.mp hpk with ⟨hprod, hpow⟩
    rcases Finset.mem_product.mp hprod with ⟨hpq, hkx⟩
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpq
    have hpdvd : p ∣ q := Nat.dvd_of_mem_primeFactors hpq
    have hk : 0 < k := (Finset.mem_Icc.mp hkx).1
    have hpp : IsPrimePow (p ^ k) :=
      (isPrimePow_nat_iff (p ^ k)).mpr ⟨p, k, hp, hk, rfl⟩
    have hncop : ¬Nat.Coprime (p ^ k) q := by
      rw [not_coprime_iff_minFac_dvd_of_isPrimePow hpp,
        hp.pow_minFac hk.ne']
      exact hpdvd
    have hone : 1 ≤ p ^ k := one_le_pow₀ hp.one_le
    have hnmem : p ^ k ∈
        (Finset.Icc 1 x).filter
          (fun n => IsPrimePow n ∧ ¬Nat.Coprime n q) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hone, hpow⟩, hpp, hncop⟩
    refine ⟨p ^ k, hnmem, ?_⟩
    simp [hp.pow_minFac hk.ne', hp.factorization_pow]
  · intro n hn
    rfl

theorem sum_prime_powers_log_le_log
    {x p : ℕ} (hx : 2 ≤ x) (hp : Nat.Prime p) :
    (∑ k ∈ Finset.Icc 1 x with p ^ k ≤ x,
      Real.log (p : ℝ)) ≤ Real.log (x : ℝ) := by
  have hx0 : x ≠ 0 := by omega
  have hfilter :
      (Finset.Icc 1 x).filter (fun k => p ^ k ≤ x) =
        Finset.Icc 1 (p.log x) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, _⟩, hpow⟩
      exact ⟨hk1, Nat.le_log_of_pow_le hp.one_lt hpow⟩
    · rintro ⟨hk1, hklog⟩
      have hpow : p ^ k ≤ x :=
        (Nat.le_log_iff_pow_le hp.one_lt hx0).mp hklog
      have hkx : k ≤ x :=
        (Nat.lt_pow_self hp.one_lt).le.trans hpow
      exact ⟨⟨hk1, hkx⟩, hpow⟩
  rw [hfilter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast hp.one_lt)
  have hnatlog : (p.log x : ℝ) ≤ Real.log (x : ℝ) / Real.log (p : ℝ) := by
    simpa [Real.logb] using Real.natLog_le_logb x p
  have hmul := mul_le_mul_of_nonneg_right hnatlog hlogp.le
  field_simp [hlogp.ne'] at hmul
  simpa [Nat.cast_ofNat] using hmul

theorem primePowerCorrectionMass_le_log_mul_card_primeFactors
    {x q : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q) :
    primePowerCorrectionMass x q ≤
      Real.log (x : ℝ) * (q.primeFactors.card : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  rw [primePowerCorrectionMass_eq_pair_sum hq0]
  calc
    (∑ pk ∈ primePowerCorrectionPairs x q,
        Real.log (pk.1 : ℝ)) =
        ∑ p ∈ q.primeFactors,
          ∑ k ∈ Finset.Icc 1 x with p ^ k ≤ x,
            Real.log (p : ℝ) := by
      simp only [primePowerCorrectionPairs, Finset.sum_filter,
        Finset.sum_product]
    _ ≤ ∑ p ∈ q.primeFactors, Real.log (x : ℝ) := by
      apply Finset.sum_le_sum
      intro p hpq
      exact sum_prime_powers_log_le_log hx
        (Nat.prime_of_mem_primeFactors hpq)
    _ = Real.log (x : ℝ) * (q.primeFactors.card : ℝ) := by
      simp [Finset.sum_const, mul_comm]

theorem card_primeFactors_le_two_mul_log
    {q : ℕ} (hq : 1 ≤ q) :
    (q.primeFactors.card : ℝ) ≤ 2 * Real.log (q : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  have htwo_prod : 2 ^ q.primeFactors.card ≤
      ∏ p ∈ q.primeFactors, p := by
    apply Finset.pow_card_le_prod
    intro p hpq
    exact (Nat.prime_of_mem_primeFactors hpq).two_le
  have hprod_q : (∏ p ∈ q.primeFactors, p) ≤ q :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  have hpow_q : 2 ^ q.primeFactors.card ≤ q := htwo_prod.trans hprod_q
  have hlog_le : Real.log ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤
      Real.log (q : ℝ) := by
    apply Real.log_le_log
    · positivity
    · exact_mod_cast hpow_q
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog_le
  have hhalf_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    exact h
  have hcard_half : (q.primeFactors.card : ℝ) * (1 / 2) ≤
      (q.primeFactors.card : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hhalf_log_two (by positivity)
  nlinarith

theorem norm_primePowerCorrectionSum_le_mass
    (x q r : ℕ) (χ : DirichletCharacter ℂ r) :
    ‖primePowerCorrectionSum x q r χ‖ ≤
      primePowerCorrectionMass x q := by
  unfold primePowerCorrectionSum primePowerCorrectionMass
  refine norm_sum_le_of_le _ fun n _ => ?_
  rw [norm_mul, Complex.norm_of_nonneg (Real.log_natCast_nonneg _)]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (χ.norm_le_one (n : ZMod r))
      (Real.log_natCast_nonneg n.minFac)

theorem norm_primePowerCorrectionSum_le_log_mul_sq
    {x q r : ℕ} (χ : DirichletCharacter ℂ r)
    (hx : 2 ≤ x) (hq : 1 ≤ q) :
    ‖primePowerCorrectionSum x q r χ‖ ≤
      (Real.log ((q * x : ℕ) : ℝ)) ^ 2 := by
  have hlogx : 0 ≤ Real.log (x : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  have hcard := card_primeFactors_le_two_mul_log hq
  have hcard_mul :
      Real.log (x : ℝ) * (q.primeFactors.card : ℝ) ≤
        Real.log (x : ℝ) * (2 * Real.log (q : ℝ)) :=
    mul_le_mul_of_nonneg_left hcard hlogx
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hx0 : (x : ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  calc
    ‖primePowerCorrectionSum x q r χ‖ ≤
        primePowerCorrectionMass x q :=
      norm_primePowerCorrectionSum_le_mass x q r χ
    _ ≤ Real.log (x : ℝ) * (q.primeFactors.card : ℝ) :=
      primePowerCorrectionMass_le_log_mul_card_primeFactors hx hq
    _ ≤ Real.log (x : ℝ) * (2 * Real.log (q : ℝ)) := hcard_mul
    _ ≤ (Real.log (q : ℝ) + Real.log (x : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (Real.log (q : ℝ) - Real.log (x : ℝ))]
    _ = (Real.log ((q * x : ℕ) : ℝ)) ^ 2 := by
      rw [Nat.cast_mul, Real.log_mul hq0 hx0]

theorem norm_primitiveTwistedChebyshevSum_sub_le_log_mul_sq
    {x q : ℕ} (χ : DirichletCharacter ℂ q)
    (hx : 2 ≤ x) (hq : 1 ≤ q) :
    ‖twistedChebyshevSum x χ.conductor χ.primitiveCharacter -
        twistedChebyshevSum x q χ‖ ≤
      (Real.log ((q * x : ℕ) : ℝ)) ^ 2 := by
  rw [primitiveTwistedChebyshevSum_eq_add_primePowerCorrection]
  simpa using
    norm_primePowerCorrectionSum_le_log_mul_sq χ.primitiveCharacter hx hq

abbrev primitiveCharacters (d : ℕ) :=
  {ψ : DirichletCharacter ℂ d // ψ.IsPrimitive}

noncomputable instance primitiveCharactersFintype (d : ℕ) :
    Fintype (primitiveCharacters d) := Fintype.ofFinite _

noncomputable def characterOrthogonalityKernel (q a n : ℕ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q,
    χ (a : ZMod q)⁻¹ * χ (n : ZMod q)

theorem characterOrthogonalityKernel_eq_of_coprime
    {q a n : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
    characterOrthogonalityKernel q a n =
      if (a : ZMod q) = (n : ZMod q) then (q.totient : ℂ) else 0 := by
  unfold characterOrthogonalityKernel
  have hunit : IsUnit (a : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact ha
  simpa using
    (DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit (n : ZMod q))

theorem characterOrthogonalityKernel_eq_mod_of_coprime
    {q a n : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
    characterOrthogonalityKernel q a n =
      if a % q = n % q then (q.totient : ℂ) else 0 := by
  rw [characterOrthogonalityKernel_eq_of_coprime ha]
  congr 1
  simpa using (ZMod.natCast_eq_natCast_iff' a n q)

theorem inv_totient_mul_characterOrthogonalityKernel
    {q a n : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
    (q.totient : ℂ)⁻¹ * characterOrthogonalityKernel q a n =
      if a % q = n % q then 1 else 0 := by
  rw [characterOrthogonalityKernel_eq_mod_of_coprime ha]
  split_ifs
  · rw [inv_mul_cancel₀]
    norm_num [Nat.totient_pos.mpr q.pos_of_neZero, NeZero.ne q]
  · simp

theorem chebyshevProgressionSum_complex_eq_character_average
    {x q a : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
    (chebyshevProgressionSum x q a : ℂ) =
      (q.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          χ (a : ZMod q)⁻¹ * twistedChebyshevSum x q χ := by
  simp only [chebyshevProgressionSum, twistedChebyshevSum, Complex.ofReal_sum]
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  change (if n % q = a % q then (ArithmeticFunction.vonMangoldt n : ℂ) else 0) =
    ((q.totient : ℂ)⁻¹ * characterOrthogonalityKernel q a n) *
      (ArithmeticFunction.vonMangoldt n : ℂ)
  rw [inv_totient_mul_characterOrthogonalityKernel ha]
  by_cases h : n % q = a % q
  · have h' : a % q = n % q := h.symm
    rw [if_pos h, if_pos h']
    simp
  · have h' : ¬a % q = n % q := fun h'' => h h''.symm
    rw [if_neg h, if_neg h']
    simp

theorem primitiveCharacter_eq_one_iff
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter = 1 ↔ χ = 1 := by
  constructor
  · intro h
    have hchange := χ.changeLevel_primitiveCharacter
    rw [h, DirichletCharacter.changeLevel_one] at hchange
    exact hchange.symm
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one

theorem centeredPrimitive_sub_centered_eq
    {x q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    centeredTwistedChebyshevSum x χ.conductor χ.primitiveCharacter -
        centeredTwistedChebyshevSum x q χ =
      twistedChebyshevSum x χ.conductor χ.primitiveCharacter -
        twistedChebyshevSum x q χ := by
  classical
  simp only [centeredTwistedChebyshevSum]
  by_cases hχ : χ = 1
  · have hp := (primitiveCharacter_eq_one_iff χ).mpr hχ
    simp only [if_pos hχ, if_pos hp]
    ring
  · have hp : χ.primitiveCharacter ≠ 1 := fun hp => hχ ((primitiveCharacter_eq_one_iff χ).mp hp)
    simp only [if_neg hχ, if_neg hp, sub_zero]

theorem chebyshevProgressionSum_sub_global_eq_centered_character_average
    {x q a : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
    ((chebyshevProgressionSum x q a -
        Chebyshev.psi (x : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          χ (a : ZMod q)⁻¹ * centeredTwistedChebyshevSum x q χ := by
  classical
  have hraw := chebyshevProgressionSum_complex_eq_character_average
    (x := x) (q := q) (a := a) ha
  have hone_inv : (1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ = 1 := by
    have hunit : IsUnit (a : ZMod q) := by
      rw [ZMod.isUnit_iff_coprime]
      exact ha
    rcases hunit with ⟨u, hu⟩
    rw [← hu]
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply_coe (R' := ℂ) (u⁻¹)
  simp_rw [centeredTwistedChebyshevSum]
  simp only [Complex.ofReal_sub, Complex.ofReal_div, hraw]
  rw [Finset.mul_sum]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  simp only [mul_ite, mul_zero, Fintype.sum_ite_eq', hone_inv, one_mul]
  rw [← Finset.mul_sum]
  push_cast
  ring

theorem abs_chebyshevProgressionSum_sub_global_le_centered_average
    {x q a : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
    |chebyshevProgressionSum x q a -
        Chebyshev.psi (x : ℝ) / (q.totient : ℝ)| ≤
      (q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          ‖centeredTwistedChebyshevSum x q χ‖ := by
  have hunit : IsUnit (a : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact ha
  rcases hunit with ⟨u, hu⟩
  have hχnorm (χ : DirichletCharacter ℂ q) :
      ‖χ (a : ZMod q)⁻¹‖ = 1 := by
    rw [← hu, ZMod.inv_coe_unit]
    exact χ.unit_norm_eq_one (u⁻¹)
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  change ‖((chebyshevProgressionSum x q a -
      Chebyshev.psi (x : ℝ) / (q.totient : ℝ) : ℝ) : ℂ)‖ ≤ _
  rw [chebyshevProgressionSum_sub_global_eq_centered_character_average ha]
  rw [norm_mul]
  have hinvnorm : ‖(q.totient : ℂ)⁻¹‖ = (q.totient : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  rw [hinvnorm]
  apply mul_le_mul_of_nonneg_left
  · apply norm_sum_le_of_le
    intro χ _hχ
    simp only [norm_mul, hχnorm, one_mul, le_refl]
  · positivity

theorem norm_centeredTwistedChebyshevSum_le_log_sq_add_primitive
    {x q : ℕ} (χ : DirichletCharacter ℂ q)
    (hx : 2 ≤ x) (hq : 1 ≤ q) :
    ‖centeredTwistedChebyshevSum x q χ‖ ≤
      (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
        ‖centeredTwistedChebyshevSum
          x χ.conductor χ.primitiveCharacter‖ := by
  have hq0 : q ≠ 0 := by omega
  let : NeZero q := ⟨hq0⟩
  have hdiff := centeredPrimitive_sub_centered_eq (x := x) χ
  have hraw := norm_primitiveTwistedChebyshevSum_sub_le_log_mul_sq χ hx hq
  have hcenter :
      ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter -
            centeredTwistedChebyshevSum x q χ‖ ≤
        (Real.log ((q * x : ℕ) : ℝ)) ^ 2 := by
    rw [hdiff]
    exact hraw
  calc
    ‖centeredTwistedChebyshevSum x q χ‖ =
        ‖centeredTwistedChebyshevSum
            x χ.conductor χ.primitiveCharacter -
          (centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter -
            centeredTwistedChebyshevSum x q χ)‖ := by
      congr 1
      ring
    _ ≤ ‖centeredTwistedChebyshevSum
            x χ.conductor χ.primitiveCharacter‖ +
        ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter -
            centeredTwistedChebyshevSum x q χ‖ := norm_sub_le _ _
    _ ≤ ‖centeredTwistedChebyshevSum
            x χ.conductor χ.primitiveCharacter‖ +
        (Real.log ((q * x : ℕ) : ℝ)) ^ 2 := by
      simpa [add_comm] using
        (add_le_add_left hcenter
          ‖centeredTwistedChebyshevSum
            x χ.conductor χ.primitiveCharacter‖)
    _ = (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
        ‖centeredTwistedChebyshevSum
          x χ.conductor χ.primitiveCharacter‖ := by ring

theorem inv_totient_mul_sum_norm_centered_le_log_sq_add_primitive
    {x q : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q) :
    (q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          ‖centeredTwistedChebyshevSum x q χ‖ ≤
      (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter‖ := by
  have hq0 : q ≠ 0 := by omega
  let : NeZero q := ⟨hq0⟩
  have hpoint : ∀ χ : DirichletCharacter ℂ q,
      ‖centeredTwistedChebyshevSum x q χ‖ ≤
        (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
          ‖centeredTwistedChebyshevSum
            x χ.conductor χ.primitiveCharacter‖ := by
    intro χ
    exact norm_centeredTwistedChebyshevSum_le_log_sq_add_primitive χ hx hq
  have hsum :
      ∑ χ : DirichletCharacter ℂ q,
          ‖centeredTwistedChebyshevSum x q χ‖ ≤
        (q.totient : ℝ) * (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
          ∑ χ : DirichletCharacter ℂ q,
            ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter‖ := by
    calc
      ∑ χ : DirichletCharacter ℂ q,
          ‖centeredTwistedChebyshevSum x q χ‖ ≤
          ∑ χ : DirichletCharacter ℂ q,
            ((Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
              ‖centeredTwistedChebyshevSum
                x χ.conductor χ.primitiveCharacter‖) := by
        apply Finset.sum_le_sum
        intro χ hχ
        exact hpoint χ
      _ = (q.totient : ℝ) * (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
          ∑ χ : DirichletCharacter ℂ q,
            ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter‖ := by
        rw [Finset.sum_add_distrib]
        have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
          rw [← Nat.card_eq_fintype_card]
          exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
        simp [hcard, Finset.sum_const, nsmul_eq_mul]
  have hphi : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq0)
  have hmul := mul_le_mul_of_nonneg_left hsum
    (inv_nonneg.mpr hphi.le)
  calc
    (q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          ‖centeredTwistedChebyshevSum x q χ‖ ≤
      (q.totient : ℝ)⁻¹ *
        ((q.totient : ℝ) * (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
          ∑ χ : DirichletCharacter ℂ q,
            ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter‖) := hmul
    _ = (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter‖ := by
      field_simp [hphi.ne']

theorem abs_chebyshevProgressionSum_sub_global_le_log_sq_add_primitive_average
    {x q a : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q)
    (ha : Nat.Coprime a q) :
    |chebyshevProgressionSum x q a -
        Chebyshev.psi (x : ℝ) / (q.totient : ℝ)| ≤
      (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            ‖centeredTwistedChebyshevSum
              x χ.conductor χ.primitiveCharacter‖ := by
  have hq0 : q ≠ 0 := by omega
  let : NeZero q := ⟨hq0⟩
  exact (abs_chebyshevProgressionSum_sub_global_le_centered_average ha).trans
    (inv_totient_mul_sum_norm_centered_le_log_sq_add_primitive hx hq)

abbrev charactersOfConductor (q d : ℕ) :=
  {χ : DirichletCharacter ℂ q // χ.conductor = d}

noncomputable def primitiveCharactersEquivConductorFiber
    {q d : ℕ} (hq : 0 < q) (hd : d ∣ q) :
    primitiveCharacters d ≃ charactersOfConductor q d := by
  letI : NeZero q := ⟨by omega⟩
  let f : primitiveCharacters d → charactersOfConductor q d := fun ψ ↦
    ⟨DirichletCharacter.changeLevel hd ψ.1, by
      rw [DirichletCharacter.conductor_changeLevel ψ.1 hd]
      exact (DirichletCharacter.isPrimitive_def ψ.1).mp ψ.2⟩
  have hf_injective : Function.Injective f := by
    intro ψ ψ' h
    apply Subtype.ext
    apply DirichletCharacter.changeLevel_injective hd
    exact congrArg Subtype.val h
  have hf_surjective : Function.Surjective f := by
    intro χ
    rcases χ with ⟨χ, hχ⟩
    subst d
    refine ⟨⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩, ?_⟩
    apply Subtype.ext
    exact χ.changeLevel_primitiveCharacter
  exact Equiv.ofBijective f ⟨hf_injective, hf_surjective⟩

theorem sum_characters_of_conductor_eq_sum_primitive
    {q d : ℕ} (hq : 0 < q) (hd : d ∣ q)
    {M : Type*} [AddCommMonoid M]
    (F : DirichletCharacter ℂ q → M) :
    (∑ χ : charactersOfConductor q d, F χ.1) =
      ∑ ψ : primitiveCharacters d,
        F (DirichletCharacter.changeLevel hd ψ.1) := by
  let : NeZero q := ⟨by omega⟩
  apply Fintype.sum_equiv (primitiveCharactersEquivConductorFiber hq hd).symm
      (fun χ : charactersOfConductor q d ↦ F χ.1)
      (fun ψ : primitiveCharacters d ↦
        F (DirichletCharacter.changeLevel hd ψ.1))
  intro χ
  have hχ := (primitiveCharactersEquivConductorFiber hq hd).apply_symm_apply χ
  exact (congrArg (fun z : charactersOfConductor q d ↦ F z.1) hχ).symm

noncomputable def conductorDivisor {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) : q.divisors :=
  ⟨χ.conductor, Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, by omega⟩⟩

noncomputable def conductorFiberEquiv {q : ℕ} (hq : 0 < q)
    (d : q.divisors) :
    {χ : DirichletCharacter ℂ q // conductorDivisor hq χ = d} ≃
      charactersOfConductor q d.1 where
  toFun χ := ⟨χ.1, congrArg Subtype.val χ.2⟩
  invFun χ := ⟨χ.1, Subtype.ext χ.2⟩
  left_inv χ := by
    apply Subtype.ext
    rfl
  right_inv χ := by
    apply Subtype.ext
    rfl

theorem sum_characters_eq_sum_conductor_fibers
    {q : ℕ} (hq : 0 < q)
    {M : Type*} [AddCommMonoid M]
    (F : DirichletCharacter ℂ q → M) :
    (∑ χ : DirichletCharacter ℂ q, F χ) =
      ∑ d : q.divisors,
        ∑ χ : charactersOfConductor q d.1, F χ.1 := by
  let g := conductorDivisor hq
  have hfiber := Fintype.sum_fiberwise g F
  rw [← hfiber]
  apply Fintype.sum_congr
  intro d
  exact Fintype.sum_equiv (conductorFiberEquiv hq d)
    (fun χ : {χ : DirichletCharacter ℂ q // g χ = d} ↦ F χ.1)
    (fun χ : charactersOfConductor q d.1 ↦ F χ.1)
    (fun χ ↦ rfl)

theorem sum_characters_eq_sum_divisor_primitive
    {q : ℕ} (hq : 0 < q)
    {M : Type*} [AddCommMonoid M]
    (F : DirichletCharacter ℂ q → M) :
    (∑ χ : DirichletCharacter ℂ q, F χ) =
      ∑ d : q.divisors,
        ∑ ψ : primitiveCharacters d.1,
          F (DirichletCharacter.changeLevel
            (Nat.dvd_of_mem_divisors d.2) ψ.1) := by
  rw [sum_characters_eq_sum_conductor_fibers hq F]
  apply Fintype.sum_congr
  intro d
  exact sum_characters_of_conductor_eq_sum_primitive hq
    (Nat.dvd_of_mem_divisors d.2) F

def positiveFactorPairs (Q : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc 0 Q ×ˢ Finset.Ioc 0 Q).filter
    (fun p ↦ p.1 * p.2 ≤ Q)

theorem sum_divisorsAntidiagonal_up_to_eq_sum_positiveFactorPairs
    {Q : ℕ} {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) :
    (∑ q ∈ Finset.Ioc 0 Q,
      ∑ p ∈ q.divisorsAntidiagonal, f p.1 p.2) =
      ∑ p ∈ positiveFactorPairs Q, f p.1 p.2 := by
  let T : Finset ℕ := Finset.Ioc 0 Q
  let g : ℕ × ℕ → ℕ := fun p ↦ p.1 * p.2
  have hmaps : ∀ p ∈ positiveFactorPairs Q, g p ∈ T := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp, hprod⟩
    rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
    rw [Finset.mem_Ioc] at hp₁ hp₂
    exact Finset.mem_Ioc.mpr ⟨Nat.mul_pos hp₁.1 hp₂.1, hprod⟩
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := positiveFactorPairs Q) (t := T) hmaps
    (fun p ↦ f p.1 p.2)
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le (N := Q)]
  · apply Finset.sum_congr
    · ext p
      simp only [positiveFactorPairs, g, Finset.mem_filter]
      constructor
      · rintro ⟨hp, hprod⟩
        exact ⟨⟨hp, hprod.le.trans (Finset.mem_Ioc.mp hq).2⟩, hprod⟩
      · rintro ⟨⟨hp, _⟩, hprod⟩
        exact ⟨hp, hprod⟩
    · intro p _
      rfl
  · exact (Finset.mem_Ioc.mp hq).1.ne'
  · exact (Finset.mem_Ioc.mp hq).2

theorem sum_divisors_up_to_eq_sum_positiveFactorPairs
    {Q : ℕ} {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) :
    (∑ q ∈ Finset.Ioc 0 Q,
      ∑ d ∈ q.divisors, f q d) =
      ∑ p ∈ positiveFactorPairs Q,
        f (p.1 * p.2) p.1 := by
  calc
    (∑ q ∈ Finset.Ioc 0 Q, ∑ d ∈ q.divisors, f q d) =
        ∑ q ∈ Finset.Ioc 0 Q,
          ∑ p ∈ q.divisorsAntidiagonal,
            f (p.1 * p.2) p.1 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [← Nat.sum_divisorsAntidiagonal
        (f := fun d _k ↦ f q d)]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Nat.mem_divisorsAntidiagonal] at hp
      rw [hp.1]
    _ = _ :=
      sum_divisorsAntidiagonal_up_to_eq_sum_positiveFactorPairs
        (fun d k ↦ f (d * k) d)

theorem sum_primitive_conductors_up_to_eq_sum_positiveFactorPairs
    {Q : ℕ} {M : Type*} [AddCommMonoid M]
    (F : ∀ {q d : ℕ}, d ∣ q → primitiveCharacters d → M) :
    (∑ q ∈ Finset.Ioc 0 Q,
      ∑ d : q.divisors,
        ∑ ψ : primitiveCharacters d.1,
          F (Nat.dvd_of_mem_divisors d.2) ψ) =
      ∑ p ∈ positiveFactorPairs Q,
        ∑ ψ : primitiveCharacters p.1,
          F (Nat.dvd_mul_right p.1 p.2) ψ := by
  let f : ℕ → ℕ → M := fun q d ↦
    if h : d ∣ q then
      ∑ ψ : primitiveCharacters d, F h ψ
    else 0
  have hdiv :
      (∑ q ∈ Finset.Ioc 0 Q,
        ∑ d : q.divisors,
          ∑ ψ : primitiveCharacters d.1,
            F (Nat.dvd_of_mem_divisors d.2) ψ) =
        ∑ q ∈ Finset.Ioc 0 Q,
          ∑ d ∈ q.divisors, f q d := by
    apply Finset.sum_congr rfl
    intro q hq
    calc
      (∑ d : q.divisors,
          ∑ ψ : primitiveCharacters d.1,
            F (Nat.dvd_of_mem_divisors d.2) ψ) =
          ∑ d : q.divisors, f q d.1 := by
        apply Fintype.sum_congr
        intro d
        simp only [f, dif_pos (Nat.dvd_of_mem_divisors d.2)]
      _ = ∑ d ∈ q.divisors, f q d :=
        (Finset.sum_subtype q.divisors
          (fun _ ↦ Iff.rfl) (f q)).symm
  rw [hdiv, sum_divisors_up_to_eq_sum_positiveFactorPairs]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [f, dif_pos (Nat.dvd_mul_right p.1 p.2)]

theorem sum_allModuli_log_sq_le
    (x Q : ℕ) (hx : 2 ≤ x) :
    (∑ q ∈ Finset.Icc 1 Q,
      Real.log ((q * x : ℕ) : ℝ) ^ 2) ≤
      (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, Real.log ((Q * x : ℕ) : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      apply pow_le_pow_left₀ (Real.log_natCast_nonneg _)
      apply Real.log_le_log
      · exact_mod_cast Nat.mul_pos (Finset.mem_Icc.mp hq).1 (Nat.zero_lt_of_lt hx)
      · exact_mod_cast Nat.mul_le_mul_right x (Finset.mem_Icc.mp hq).2
    _ = _ := by simp [nsmul_eq_mul]

noncomputable def primitiveCenteredEndpointMaximum
    (x d : ℕ) (ψ : primitiveCharacters d) : ℝ :=
  if hx : 2 ≤ x then
    (Finset.Icc 2 x).sup' (weightedEndpointRange_nonempty hx)
      (fun y ↦ ‖centeredTwistedChebyshevSum y d ψ.1‖)
  else 0

noncomputable def inducingPrimitiveCenteredEndpointMaximum
    (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  primitiveCenteredEndpointMaximum x χ.conductor
    ⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩

theorem centeredProgressionEndpointMaximum_le_log_sq_add_primitive
    {x q a : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q)
    (ha : Nat.Coprime a q) :
    (Finset.Icc 2 x).sup' (weightedEndpointRange_nonempty hx) (fun y ↦
      |chebyshevProgressionSum y q a -
        Chebyshev.psi (y : ℝ) / (q.totient : ℝ)|) ≤
      (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            inducingPrimitiveCenteredEndpointMaximum x q χ := by
  have hq0 : q ≠ 0 := by omega
  let : NeZero q := ⟨hq0⟩
  apply Finset.sup'_le (weightedEndpointRange_nonempty hx)
  intro y hy
  have hyBounds : 2 ≤ y ∧ y ≤ x := Finset.mem_Icc.mp hy
  have hqyPos : 0 < q * y := Nat.mul_pos (by omega) (by omega)
  have hqyOne : 1 ≤ q * y := Nat.one_le_iff_ne_zero.mpr hqyPos.ne'
  have hlogNonneg : 0 ≤ Real.log ((q * y : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hqyOne
  have hlogLe :
      Real.log ((q * y : ℕ) : ℝ) ≤
        Real.log ((q * x : ℕ) : ℝ) := by
    apply Real.log_le_log
    · exact_mod_cast hqyPos
    · exact_mod_cast Nat.mul_le_mul_left q hyBounds.2
  have hlogSq :
      (Real.log ((q * y : ℕ) : ℝ)) ^ 2 ≤
        (Real.log ((q * x : ℕ) : ℝ)) ^ 2 :=
    (sq_le_sq₀ hlogNonneg (hlogNonneg.trans hlogLe)).2 hlogLe
  have hprimitive (χ : DirichletCharacter ℂ q) :
      ‖centeredTwistedChebyshevSum
          y χ.conductor χ.primitiveCharacter‖ ≤
        inducingPrimitiveCenteredEndpointMaximum x q χ := by
    unfold inducingPrimitiveCenteredEndpointMaximum
      primitiveCenteredEndpointMaximum
    rw [dif_pos hx]
    exact Finset.le_sup'
      (fun z ↦ ‖centeredTwistedChebyshevSum
        z χ.conductor χ.primitiveCharacter‖) hy
  have hsum :
      (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            ‖centeredTwistedChebyshevSum
              y χ.conductor χ.primitiveCharacter‖ ≤
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            inducingPrimitiveCenteredEndpointMaximum x q χ := by
    apply mul_le_mul_of_nonneg_left
    · apply Finset.sum_le_sum
      intro χ hχ
      exact hprimitive χ
    · positivity
  exact
    (abs_chebyshevProgressionSum_sub_global_le_log_sq_add_primitive_average
      hyBounds.1 hq ha).trans (add_le_add hlogSq hsum)

theorem centeredProgressionResidueEndpointMaximum_le_log_sq_add_primitive
    {x q : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q) :
    (Finset.Icc 2 x).sup' (weightedEndpointRange_nonempty hx) (fun y ↦
      (coprimeResidues q).sup'
          (coprimeResidues_nonempty (by omega)) (fun a ↦
        |chebyshevProgressionSum y q a -
          Chebyshev.psi (y : ℝ) / (q.totient : ℝ)|)) ≤
      (Real.log ((q * x : ℕ) : ℝ)) ^ 2 +
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            inducingPrimitiveCenteredEndpointMaximum x q χ := by
  apply Finset.sup'_le (weightedEndpointRange_nonempty hx)
  intro y hy
  apply Finset.sup'_le (coprimeResidues_nonempty (by omega))
  intro a ha
  have haCoprime : Nat.Coprime a q := by
    unfold coprimeResidues at ha
    exact (Finset.mem_filter.mp ha).2
  exact (Finset.le_sup'
      (fun z ↦ |chebyshevProgressionSum z q a -
        Chebyshev.psi (z : ℝ) / (q.totient : ℝ)|) hy).trans
    (centeredProgressionEndpointMaximum_le_log_sq_add_primitive
      hx hq haCoprime)

theorem primitiveCenteredEndpointMaximum_one
    (x : ℕ) (ψ : primitiveCharacters 1) :
    primitiveCenteredEndpointMaximum x 1 ψ = 0 := by
  classical
  unfold primitiveCenteredEndpointMaximum
  split_ifs with hx
  · rw [Finset.sup'_eq_of_forall]
    intro y hy
    rw [show (ψ.1 : DirichletCharacter ℂ 1) = 1 by
      exact DirichletCharacter.level_one ψ.1]
    simp [centeredTwistedChebyshevSum_one]
  · rfl

theorem sum_primitiveCenteredEndpointMaximum_one (x : ℕ) :
    (∑ ψ : primitiveCharacters 1,
      primitiveCenteredEndpointMaximum x 1 ψ) = 0 := by
  apply Fintype.sum_eq_zero
  intro ψ
  exact primitiveCenteredEndpointMaximum_one x ψ

theorem primitiveCharacter_apply_eq_of_isPrimitive
    {d : ℕ} (ψ : primitiveCharacters d) (a : ℤ) :
    ψ.1.primitiveCharacter a = ψ.1 a := by
  by_cases hcop : IsCoprime a d
  · simpa using ψ.1.primitiveCharacter_apply_of_isCoprime hcop
  · have hcon : ψ.1.conductor = d :=
      (DirichletCharacter.isPrimitive_def ψ.1).mp ψ.2
    have hcop' : ¬IsCoprime a ψ.1.conductor := by
      simpa [hcon] using hcop
    have hzero1 : ψ.1.primitiveCharacter a = 0 :=
      (DirichletCharacter.apply_eq_zero_iff _ _).2 hcop'
    have hzero2 : ψ.1 a = 0 :=
      (DirichletCharacter.apply_eq_zero_iff _ _).2 hcop
    rw [hzero1, hzero2]

theorem centeredTwistedChebyshevSum_changeLevel_primitive
    {y q d : ℕ} (hq : 0 < q) (hd : d ∣ q)
    (ψ : primitiveCharacters d) :
    centeredTwistedChebyshevSum y
        (DirichletCharacter.changeLevel hd ψ.1).conductor
        (DirichletCharacter.changeLevel hd ψ.1).primitiveCharacter =
      centeredTwistedChebyshevSum y d ψ.1 := by
  let : NeZero q := ⟨by omega⟩
  have hcon :
      (DirichletCharacter.changeLevel hd ψ.1).conductor = d := by
    rw [DirichletCharacter.conductor_changeLevel]
    exact (DirichletCharacter.isPrimitive_def ψ.1).mp ψ.2
  have hval (n : ℕ) :
      (DirichletCharacter.changeLevel hd ψ.1).primitiveCharacter n =
        ψ.1 n := by
    have h₁ := DirichletCharacter.primitiveCharacter_changeLevel_apply hd ψ.1
      (n : ℤ)
    have h₂ := primitiveCharacter_apply_eq_of_isPrimitive ψ (n : ℤ)
    simpa using h₁.trans h₂
  have hprincipal :
      ((DirichletCharacter.changeLevel hd ψ.1).primitiveCharacter = 1) ↔
        (ψ.1 = 1) := by
    rw [primitiveCharacter_eq_one_iff]
    exact DirichletCharacter.changeLevel_eq_one_iff hd
  unfold centeredTwistedChebyshevSum
  congr 1
  · unfold twistedChebyshevSum
    apply Finset.sum_congr rfl
    intro n hn
    rw [hval]
  · by_cases h :
        (DirichletCharacter.changeLevel hd ψ.1).primitiveCharacter = 1
    · rw [if_pos h, if_pos (hprincipal.mp h)]
    · rw [if_neg h, if_neg (fun hp ↦ h (hprincipal.mpr hp))]

theorem inducingPrimitiveCenteredEndpointMaximum_changeLevel
    {x q d : ℕ} (hq : 0 < q) (hd : d ∣ q)
    (ψ : primitiveCharacters d) :
    inducingPrimitiveCenteredEndpointMaximum x q
        (DirichletCharacter.changeLevel hd ψ.1) =
      primitiveCenteredEndpointMaximum x d ψ := by
  classical
  unfold inducingPrimitiveCenteredEndpointMaximum
    primitiveCenteredEndpointMaximum
  split_ifs with hx
  · apply Finset.sup'_congr (weightedEndpointRange_nonempty hx) rfl
    intro y hy
    rw [centeredTwistedChebyshevSum_changeLevel_primitive hq hd ψ]
  · rfl

theorem sum_inducingPrimitiveCenteredEndpointMaximum_eq_divisors
    {x q : ℕ} (hq : 0 < q) :
    (∑ χ : DirichletCharacter ℂ q,
      inducingPrimitiveCenteredEndpointMaximum x q χ) =
      ∑ d : q.divisors,
        ∑ ψ : primitiveCharacters d.1,
          primitiveCenteredEndpointMaximum x d.1 ψ := by
  rw [sum_characters_eq_sum_divisor_primitive hq]
  apply Fintype.sum_congr
  intro d
  apply Fintype.sum_congr
  intro ψ
  exact inducingPrimitiveCenteredEndpointMaximum_changeLevel hq
    (Nat.dvd_of_mem_divisors d.2) ψ

theorem maxCenteredProgressionDiscrepancyUpTo_le_log_sq_add_primitive
    {x q : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q) :
    maxCenteredProgressionDiscrepancyUpTo x q ≤
      Real.log ((q * x : ℕ) : ℝ) ^ 2 +
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            inducingPrimitiveCenteredEndpointMaximum x q χ := by
  rw [maxCenteredProgressionDiscrepancyUpTo_eq_sup_endpoint_residues
    hx (by omega)]
  exact
    centeredProgressionResidueEndpointMaximum_le_log_sq_add_primitive hx hq

noncomputable def smallConductorCenteredMass
    (x Q R : ℕ) : ℝ :=
  ∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦
      p.1 ≠ 1 ∧ p.1 ≤ R),
    ((p.1 * p.2).totient : ℝ)⁻¹ *
      ∑ ψ : primitiveCharacters p.1,
        primitiveCenteredEndpointMaximum x p.1 ψ

noncomputable def largeConductorCenteredMass
    (x Q R : ℕ) : ℝ :=
  ∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦
      p.1 ≠ 1 ∧ R < p.1),
    ((p.1 * p.2).totient : ℝ)⁻¹ *
      ∑ ψ : primitiveCharacters p.1,
        primitiveCenteredEndpointMaximum x p.1 ψ

theorem sum_weightedInducingPrimitiveCenteredEndpointMaximum_eq_allFactorPairs
    (x Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q,
      (q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          inducingPrimitiveCenteredEndpointMaximum x q χ) =
      ∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦ p.1 ≠ 1),
        ((p.1 * p.2).totient : ℝ)⁻¹ *
          ∑ ψ : primitiveCharacters p.1,
            primitiveCenteredEndpointMaximum x p.1 ψ := by
  classical
  have hindex : Finset.Icc 1 Q = Finset.Ioc 0 Q := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  let F : ∀ {q d : ℕ}, d ∣ q → primitiveCharacters d → ℝ :=
    fun {q d} _ ψ ↦
      (q.totient : ℝ)⁻¹ * primitiveCenteredEndpointMaximum x d ψ
  let G : ℕ × ℕ → ℝ := fun p ↦
    ((p.1 * p.2).totient : ℝ)⁻¹ *
      ∑ ψ : primitiveCharacters p.1,
        primitiveCenteredEndpointMaximum x p.1 ψ
  have hleft :
      (∑ q ∈ Finset.Icc 1 Q,
        (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            inducingPrimitiveCenteredEndpointMaximum x q χ) =
        ∑ q ∈ Finset.Ioc 0 Q,
          ∑ d : q.divisors,
            ∑ ψ : primitiveCharacters d.1,
              F (Nat.dvd_of_mem_divisors d.2) ψ := by
    rw [hindex]
    apply Finset.sum_congr rfl
    intro q hq
    have hqpos : 0 < q := (Finset.mem_Ioc.mp hq).1
    rw [sum_inducingPrimitiveCenteredEndpointMaximum_eq_divisors hqpos]
    rw [Finset.mul_sum]
    apply Fintype.sum_congr
    intro d
    rw [Finset.mul_sum]
  have hreindex :
      (∑ q ∈ Finset.Ioc 0 Q,
        ∑ d : q.divisors,
          ∑ ψ : primitiveCharacters d.1,
            F (Nat.dvd_of_mem_divisors d.2) ψ) =
        ∑ p ∈ positiveFactorPairs Q,
          ∑ ψ : primitiveCharacters p.1,
            F (Nat.dvd_mul_right p.1 p.2) ψ :=
    sum_primitive_conductors_up_to_eq_sum_positiveFactorPairs F
  have hright :
      (∑ p ∈ positiveFactorPairs Q,
        ∑ ψ : primitiveCharacters p.1,
          F (Nat.dvd_mul_right p.1 p.2) ψ) =
        ∑ p ∈ positiveFactorPairs Q, G p := by
    apply Finset.sum_congr rfl
    intro p hp
    change (∑ ψ : primitiveCharacters p.1,
      ((p.1 * p.2).totient : ℝ)⁻¹ *
        primitiveCenteredEndpointMaximum x p.1 ψ) = G p
    unfold G
    rw [Finset.mul_sum]
  have hzero : ∀ p ∈ positiveFactorPairs Q, p.1 = 1 → G p = 0 := by
    intro p hp hp1
    rcases p with ⟨d, k⟩
    simp only at hp1 ⊢
    subst d
    apply mul_eq_zero_of_right
    exact sum_primitiveCenteredEndpointMaximum_one x
  have hfilter :
      (∑ p ∈ (positiveFactorPairs Q).filter (fun p ↦ p.1 ≠ 1), G p) =
        ∑ p ∈ positiveFactorPairs Q, G p := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    have hp1 : p.1 = 1 := by
      by_contra hpne
      exact hnot (Finset.mem_filter.mpr ⟨hp, hpne⟩)
    exact hzero p hp hp1
  exact hleft.trans (hreindex.trans (hright.trans hfilter.symm))

theorem allModulusCenteredCharacterMass_eq_small_add_large
    (x Q R : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q,
      (q.totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          inducingPrimitiveCenteredEndpointMaximum x q χ) =
      smallConductorCenteredMass x Q R +
        largeConductorCenteredMass x Q R := by
  classical
  rw [sum_weightedInducingPrimitiveCenteredEndpointMaximum_eq_allFactorPairs]
  unfold smallConductorCenteredMass largeConductorCenteredMass
  simpa only [Finset.filter_filter, not_le] using
    (Finset.sum_filter_add_sum_filter_not
      ((positiveFactorPairs Q).filter (fun p ↦ p.1 ≠ 1))
      (fun p ↦ p.1 ≤ R)
      (fun p ↦ ((p.1 * p.2).totient : ℝ)⁻¹ *
        ∑ ψ : primitiveCharacters p.1,
          primitiveCenteredEndpointMaximum x p.1 ψ)).symm

theorem
    sum_allModuli_maxCenteredProgressionDiscrepancyUpTo_le_log_sq_add_inducing
    (x Q : ℕ) (hx : 2 ≤ x) :
    (∑ q ∈ Finset.Icc 1 Q,
      maxCenteredProgressionDiscrepancyUpTo x q) ≤
      (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
        ∑ q ∈ Finset.Icc 1 Q,
          (q.totient : ℝ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ q,
              inducingPrimitiveCenteredEndpointMaximum x q χ := by
  calc
    (∑ q ∈ Finset.Icc 1 Q,
        maxCenteredProgressionDiscrepancyUpTo x q) ≤
        ∑ q ∈ Finset.Icc 1 Q,
          (Real.log ((q * x : ℕ) : ℝ) ^ 2 +
            (q.totient : ℝ)⁻¹ *
              ∑ χ : DirichletCharacter ℂ q,
                inducingPrimitiveCenteredEndpointMaximum x q χ) := by
      apply Finset.sum_le_sum
      intro q hq
      exact maxCenteredProgressionDiscrepancyUpTo_le_log_sq_add_primitive
        hx (Finset.mem_Icc.mp hq).1
    _ = (∑ q ∈ Finset.Icc 1 Q,
          Real.log ((q * x : ℕ) : ℝ) ^ 2) +
        ∑ q ∈ Finset.Icc 1 Q,
          (q.totient : ℝ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ q,
              inducingPrimitiveCenteredEndpointMaximum x q χ := by
      rw [Finset.sum_add_distrib]
    _ ≤ (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
        ∑ q ∈ Finset.Icc 1 Q,
          (q.totient : ℝ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ q,
              inducingPrimitiveCenteredEndpointMaximum x q χ :=
      add_le_add (sum_allModuli_log_sq_le x Q hx) le_rfl

theorem
    sum_maxCenteredProgressionDiscrepancyUpTo_le_log_sq_add_small_add_large
    (x Q R : ℕ) (hx : 2 ≤ x) :
    (∑ q ∈ Finset.Icc 1 Q,
      maxCenteredProgressionDiscrepancyUpTo x q) ≤
      (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
        smallConductorCenteredMass x Q R +
          largeConductorCenteredMass x Q R := by
  calc
    (∑ q ∈ Finset.Icc 1 Q,
        maxCenteredProgressionDiscrepancyUpTo x q) ≤
        (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
          ∑ q ∈ Finset.Icc 1 Q,
            (q.totient : ℝ)⁻¹ *
              ∑ χ : DirichletCharacter ℂ q,
                inducingPrimitiveCenteredEndpointMaximum x q χ :=
      sum_allModuli_maxCenteredProgressionDiscrepancyUpTo_le_log_sq_add_inducing
        x Q hx
    _ = (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
        smallConductorCenteredMass x Q R +
          largeConductorCenteredMass x Q R := by
      rw [allModulusCenteredCharacterMass_eq_small_add_large]
      ring

end PrimeGap186
