/-
Adapted from OpenAI, PrimeGaps186 (Apache-2.0), commit 61340d0.
See LICENSE-Apache-2.0.txt and NOTICE-PrimeGaps186.md.
Ported selected declarations to Mathlib v4.32.1.
-/
import Mathlib

/-! Prime indicator discrepancies on closed intervals in terms of maximal
von Mangoldt progression discrepancies. The estimate removes the higher
prime powers and the logarithmic weights before summing over moduli. -/

noncomputable section
namespace PrimeGap186
open scoped BigOperators

theorem norm_sum_range_smul_le_of_partial_sum_bound
    {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (w : ℕ → 𝕜) (z : ℕ → E) (N : ℕ) (R : ℝ)
    (hprefix : ∀ k ≤ N, ‖∑ i ∈ Finset.range k, z i‖ ≤ R) :
    ‖∑ i ∈ Finset.range N, w i • z i‖ ≤
      R * (‖w (N - 1)‖ +
        ∑ i ∈ Finset.range (N - 1), ‖w (i + 1) - w i‖) := by
  rw [Finset.sum_range_by_parts]
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ ‖w (N - 1)‖ * R +
        ∑ i ∈ Finset.range (N - 1), ‖w (i + 1) - w i‖ * R := by
      apply add_le_add
      · exact (norm_smul_le _ _).trans
          (mul_le_mul_of_nonneg_left (hprefix N le_rfl) (norm_nonneg _))
      · refine norm_sum_le_of_le _ fun i hi ↦ ?_
        exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left
          (hprefix (i + 1) (Nat.add_lt_of_lt_sub (Finset.mem_range.mp hi)).le)
          (norm_nonneg _))
    _ = _ := by rw [← Finset.sum_mul, ← add_mul, mul_comm]

noncomputable def progressionMass (f : ℕ →₀ ℂ) (q a : ℕ) : ℂ :=
  ∑ n ∈ f.support, if n % q = a % q then f n else 0

noncomputable def reducedMass (f : ℕ →₀ ℂ) (q : ℕ) : ℂ :=
  ∑ n ∈ f.support, if Nat.Coprime n q then f n else 0

noncomputable def fullDiscrepancy (f : ℕ →₀ ℂ) (q a : ℕ) : ℂ :=
  progressionMass f q a - reducedMass f q / (q.totient : ℂ)

def coprimeResidues (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (Nat.Coprime · q)

theorem coprimeResidues_nonempty {q : ℕ} (hq : 0 < q) :
    (coprimeResidues q).Nonempty := by
  by_cases hq1 : q = 1
  · subst q
    simp [coprimeResidues]
  · have hq0 : q ≠ 0 := Nat.ne_of_gt hq
    have h1q : 1 < q :=
      Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hq0, hq1⟩
    refine ⟨1, ?_⟩
    simp [coprimeResidues, h1q]

noncomputable def chebyshevProgressionSum (x q a : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x with n % q = a % q,
    ArithmeticFunction.vonMangoldt n

theorem weightedEndpointRange_nonempty {x : ℕ} (hx : 2 ≤ x) :
    (Finset.Icc 2 x).Nonempty :=
  ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩

noncomputable def centeredProgressionDiscrepancy
    (x q a : ℕ) : ℝ :=
  |chebyshevProgressionSum x q a -
    Chebyshev.psi (x : ℝ) / (q.totient : ℝ)|

noncomputable def maxCenteredProgressionDiscrepancy
    (x q : ℕ) : ℝ :=
  if hq : 0 < q then
    (coprimeResidues q).sup' (coprimeResidues_nonempty hq)
      (centeredProgressionDiscrepancy x q)
  else 0

noncomputable def maxCenteredProgressionDiscrepancyUpTo
    (x q : ℕ) : ℝ :=
  if hx : 2 ≤ x then
    (Finset.Icc 2 x).sup' (weightedEndpointRange_nonempty hx)
      (fun y ↦ maxCenteredProgressionDiscrepancy y q)
  else 0

theorem maxCenteredProgressionDiscrepancyUpTo_eq_sup_endpoint_residues
    {x q : ℕ} (hx : 2 ≤ x) (hq : 0 < q) :
    maxCenteredProgressionDiscrepancyUpTo x q =
      (Finset.Icc 2 x).sup' (weightedEndpointRange_nonempty hx) (fun y ↦
        (coprimeResidues q).sup' (coprimeResidues_nonempty hq) (fun a ↦
          |chebyshevProgressionSum y q a -
            Chebyshev.psi (y : ℝ) / (q.totient : ℝ)|)) := by
  simp only [maxCenteredProgressionDiscrepancyUpTo, dif_pos hx,
    maxCenteredProgressionDiscrepancy, dif_pos hq]
  rfl

theorem maxCenteredProgressionDiscrepancyUpTo_nonneg (x q : ℕ) :
    0 ≤ maxCenteredProgressionDiscrepancyUpTo x q := by
  by_cases hx : 2 ≤ x
  · by_cases hq : 0 < q
    · rw [maxCenteredProgressionDiscrepancyUpTo_eq_sup_endpoint_residues hx hq]
      let a := (coprimeResidues_nonempty hq).choose
      have ha : a ∈ coprimeResidues q := (coprimeResidues_nonempty hq).choose_spec
      exact Finset.le_sup'_of_le
        (fun y ↦
          (coprimeResidues q).sup' (coprimeResidues_nonempty hq) (fun b ↦
            |chebyshevProgressionSum y q b -
              Chebyshev.psi (y : ℝ) / (q.totient : ℝ)|))
        (Finset.mem_Icc.mpr ⟨le_rfl, hx⟩)
        (Finset.le_sup'_of_le
          (fun b ↦
            |chebyshevProgressionSum 2 q b -
              Chebyshev.psi (2 : ℝ) / (q.totient : ℝ)|)
          ha (abs_nonneg _))
    · simp [maxCenteredProgressionDiscrepancyUpTo,
        maxCenteredProgressionDiscrepancy, hx, hq]
  · simp [maxCenteredProgressionDiscrepancyUpTo, hx]

noncomputable def primePowerError (n : ℕ) : ℝ :=
  if n.Prime then 0 else ArithmeticFunction.vonMangoldt n

theorem primePowerError_eq (n : ℕ) :
    primePowerError n = ArithmeticFunction.vonMangoldt n -
      (if n.Prime then Real.log (n : ℝ) else 0) := by
  by_cases hn : n.Prime
  · simp [primePowerError, hn, ArithmeticFunction.vonMangoldt_apply_prime hn]
  · simp [primePowerError, hn]

theorem primePowerError_nonneg (n : ℕ) : 0 ≤ primePowerError n := by
  unfold primePowerError
  positivity

theorem sum_primePowerError_le (S : Finset ℕ) (X : ℝ) (hX : 1 ≤ X)
    (hS : S ⊆ Finset.Ioc 0 ⌊X⌋₊) :
    (∑ n ∈ S, primePowerError n) ≤ 2 * Real.sqrt X * Real.log X := by
  classical
  calc
    _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, primePowerError n :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (fun n _ _ => primePowerError_nonneg n)
    _ = Chebyshev.psi X - Chebyshev.theta X := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hn : n.Prime <;> simp [primePowerError, hn]
    _ ≤ _ := Chebyshev.psi_sub_theta_le hX

theorem sum_norm_prime_interval_le_of_joint_log_prefix_bound
    {ι : Type*} [Fintype ι] (c : ι → ℕ → ℂ)
    (L N : ℕ) (hL : 2 ≤ L) (B : ℝ)
    (hprefix : ∀ k : ℕ, k ≤ N →
      (∑ q : ι, ‖∑ n ∈ Finset.range k,
        if (L + n).Prime then (Real.log (L + n : ℕ) : ℂ) * c q (L + n)
        else 0‖) ≤ B) :
    (∑ q : ι, ‖∑ n ∈ Finset.range N,
      if (L + n).Prime then c q (L + n) else 0‖) ≤ B / Real.log (L : ℝ) := by
  classical
  let E := PiLp 1 (fun _ : ι => ℂ)
  let Z : ℕ → E := fun n => WithLp.toLp 1 (fun q : ι =>
    if (L + n).Prime then (Real.log (L + n : ℕ) : ℂ) * c q (L + n) else 0)
  let w : ℕ → ℝ := fun n => (Real.log (L + n : ℕ))⁻¹
  have hlog (n : ℕ) : 0 < Real.log (L + n : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < L + n by omega))
  have hw (n : ℕ) : 0 ≤ w n := inv_nonneg.mpr (hlog n).le
  have hmono (n : ℕ) : w (n + 1) ≤ w n := by
    apply inv_anti₀ (hlog n)
    apply Real.log_le_log
    · exact_mod_cast (show 0 < L + n by omega)
    · exact_mod_cast (show L + n ≤ L + (n + 1) by omega)
  have hsum (k : ℕ) (q : ι) :
      (∑ n ∈ Finset.range k, Z n) q =
        ∑ n ∈ Finset.range k,
          if (L + n).Prime then (Real.log (L + n : ℕ) : ℂ) * c q (L + n)
          else 0 :=
    map_sum (PiLp.projₗ (p := 1) (𝕜 := ℝ) (β := fun _ : ι => ℂ) q)
      Z (Finset.range k)
  have hbound (k : ℕ) (hk : k ≤ N) : ‖∑ n ∈ Finset.range k, Z n‖ ≤ B := by
    rw [PiLp.norm_eq_of_L1]
    simp_rw [hsum]
    exact hprefix k hk
  have hB : 0 ≤ B := by simpa using hprefix 0 (Nat.zero_le N)
  by_cases hN : N = 0
  · subst N
    simpa using div_nonneg hB (by simpa using (hlog 0).le)
  have hdiff (n : ℕ) : ‖w (n + 1) - w n‖ = w n - w (n + 1) := by
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hmono n))]
    ring
  have hvariation :
      ‖w (N - 1)‖ + ∑ n ∈ Finset.range (N - 1), ‖w (n + 1) - w n‖ = w 0 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hw (N - 1))]
    simp_rw [hdiff]
    rw [Finset.sum_range_sub']
    ring
  let P : E := WithLp.toLp 1 (fun q : ι =>
    ∑ n ∈ Finset.range N, if (L + n).Prime then c q (L + n) else 0)
  have hweighted : (∑ n ∈ Finset.range N, w n • Z n) = P := by
    apply PiLp.ext
    intro q
    calc
      (∑ n ∈ Finset.range N, w n • Z n) q =
          ∑ n ∈ Finset.range N, (w n • Z n) q :=
        map_sum (PiLp.projₗ (p := 1) (𝕜 := ℝ) (β := fun _ : ι => ℂ) q)
          (fun n => w n • Z n) (Finset.range N)
      _ = P q := by
        apply Finset.sum_congr rfl
        intro n hn
        change w n • (if (L + n).Prime then
          (Real.log (L + n : ℕ) : ℂ) * c q (L + n) else 0) =
            if (L + n).Prime then c q (L + n) else 0
        split_ifs
        · change (Real.log (L + n : ℕ))⁻¹ •
            ((Real.log (L + n : ℕ) : ℂ) * c q (L + n)) = c q (L + n)
          rw [Complex.real_smul, Complex.ofReal_inv,
            inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hlog n).ne')]
        · exact smul_zero _
  have hparts := norm_sum_range_smul_le_of_partial_sum_bound
    w Z N B hbound
  rw [hweighted, hvariation, PiLp.norm_eq_of_L1] at hparts
  simpa only [P, PiLp.toLp_apply, w, Nat.add_zero, div_eq_mul_inv] using hparts

theorem fullDiscrepancy_eq_finsupp_sum (f : ℕ →₀ ℂ) (q a : ℕ) :
    fullDiscrepancy f q a =
      f.sum (fun n z =>
        (if n % q = a % q then z else 0) -
          (if Nat.Coprime n q then z else 0) / (q.totient : ℂ)) := by
  unfold fullDiscrepancy progressionMass reducedMass Finsupp.sum
  rw [Finset.sum_sub_distrib, Finset.sum_div]

open Classical in
theorem fullDiscrepancy_sample (S : Finset ℕ) (f : ℕ → ℂ) (q a : ℕ) :
    fullDiscrepancy (∑ n ∈ S, Finsupp.single n (f n)) q a =
      ∑ n ∈ S,
        ((if n % q = a % q then f n else 0) -
          (if Nat.Coprime n q then f n else 0) / (q.totient : ℂ)) := by
  rw [fullDiscrepancy_eq_finsupp_sum, ← Finsupp.indicator_eq_sum_single]
  exact Finsupp.sum_indicator_index _ (fun n _ => by simp)

open Classical in
theorem sum_weighted_prime_interval_discrepancy_le_of_log_prefix
    (Q : Finset ℕ) (J : ℕ) (a : ℕ → ℕ) (L N : ℕ) (hL : 2 ≤ L) (B : ℝ)
    (hprefix : ∀ k : ℕ, k ≤ N →
      (∑ q ∈ Q, (q.divisors.card : ℝ) ^ J *
        ‖fullDiscrepancy
          (∑ n ∈ Finset.Ico L (L + k),
            Finsupp.single n
              (if n.Prime then (Real.log (n : ℝ) : ℂ) else 0)) q (a q)‖) ≤ B) :
    (∑ q ∈ Q, (q.divisors.card : ℝ) ^ J *
      ‖fullDiscrepancy
        (∑ n ∈ Finset.Ico L (L + N),
          Finsupp.single n (if n.Prime then (1 : ℂ) else 0)) q (a q)‖) ≤
      B / Real.log (L : ℝ) := by
  let d (q n : ℕ) : ℂ :=
    (if n % q = a q % q then 1 else 0) -
      (if Nat.Coprime n q then 1 else 0) / (q.totient : ℂ)
  let c (q : Q) (n : ℕ) : ℂ := (q.val.divisors.card : ℂ) ^ J * d q.val n
  have hsample (q k : ℕ) (v : ℕ → ℂ) :
      (∑ n ∈ Finset.range k, d q (L + n) * v (L + n)) =
        fullDiscrepancy
          (∑ n ∈ Finset.Ico L (L + k), Finsupp.single n (v n)) q (a q) := by
    rw [fullDiscrepancy_sample, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left, d, sub_mul, div_mul_eq_mul_div,
      ite_mul, one_mul, zero_mul]
  have hnorm (k : ℕ) (v : ℕ → ℂ) :
      (∑ q : Q, ‖∑ n ∈ Finset.range k, c q (L + n) * v (L + n)‖) =
        ∑ q ∈ Q, (q.divisors.card : ℝ) ^ J *
          ‖fullDiscrepancy
            (∑ n ∈ Finset.Ico L (L + k), Finsupp.single n (v n)) q (a q)‖ := by
    have hq (q : Q) :
        ‖∑ n ∈ Finset.range k, c q (L + n) * v (L + n)‖ =
          (q.val.divisors.card : ℝ) ^ J *
            ‖fullDiscrepancy
              (∑ n ∈ Finset.Ico L (L + k), Finsupp.single n (v n)) q.val (a q.val)‖ := by
      simp only [c, mul_assoc, ← Finset.mul_sum]
      rw [hsample, norm_mul, norm_pow, Complex.norm_natCast]
    simp_rw [hq]
    rw [Finset.sum_coe_sort_eq_attach]
    exact Finset.sum_attach Q (fun q : ℕ => (q.divisors.card : ℝ) ^ J *
      ‖fullDiscrepancy
        (∑ n ∈ Finset.Ico L (L + k), Finsupp.single n (v n)) q (a q)‖)
  have hlog (k : ℕ) :
      (∑ q : Q, ‖∑ n ∈ Finset.range k,
        if (L + n).Prime then (Real.log (L + n : ℕ) : ℂ) * c q (L + n)
        else 0‖) =
        ∑ q ∈ Q, (q.divisors.card : ℝ) ^ J *
          ‖fullDiscrepancy
            (∑ n ∈ Finset.Ico L (L + k),
              Finsupp.single n (if n.Prime then (Real.log (n : ℝ) : ℂ) else 0))
            q (a q)‖ := by
    rw [← hnorm k (fun n => if n.Prime then (Real.log (n : ℝ) : ℂ) else 0)]
    simp only [mul_ite, mul_comm, zero_mul]
  have hprime :
      (∑ q : Q, ‖∑ n ∈ Finset.range N, if (L + n).Prime then c q (L + n) else 0‖) =
        ∑ q ∈ Q, (q.divisors.card : ℝ) ^ J *
          ‖fullDiscrepancy
            (∑ n ∈ Finset.Ico L (L + N),
              Finsupp.single n (if n.Prime then (1 : ℂ) else 0)) q (a q)‖ := by
    rw [← hnorm N (fun n => if n.Prime then (1 : ℂ) else 0)]
    simp only [mul_ite, mul_one, mul_zero]
  rw [← hprime]
  apply sum_norm_prime_interval_le_of_joint_log_prefix_bound c L N hL B
  intro k hk
  rw [hlog]
  exact hprefix k hk

open Classical in
theorem vonMangoldt_prefix_discrepancy_le_centeredMaximum
    (N y q a : ℕ) (hy : 2 ≤ y) (hyN : y ≤ N)
    (hq : 0 < q) (ha : Nat.Coprime a q) :
    ‖fullDiscrepancy
      (∑ n ∈ Finset.Icc 1 y,
        Finsupp.single n ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) q a‖ ≤
      2 * maxCenteredProgressionDiscrepancyUpTo N q := by
  let R := coprimeResidues q
  let P := chebyshevProgressionSum y q
  let c : ℝ := Chebyshev.psi (y : ℝ) / (q.totient : ℝ)
  let E := maxCenteredProgressionDiscrepancyUpTo N q
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hmod (b : ℕ) : Nat.Coprime (b % q) q ↔ Nat.Coprime b q := by
    change Nat.gcd (b % q) q = 1 ↔ Nat.gcd b q = 1
    rw [← Nat.gcd_rec q b, Nat.gcd_comm q b]
  have hcard : R.card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext b
    simp [R, coprimeResidues, Nat.coprime_comm]
  have hE (b : ℕ) (hb : b ∈ R) : |P b - c| ≤ E := by
    dsimp only [E]
    rw [maxCenteredProgressionDiscrepancyUpTo_eq_sup_endpoint_residues
      (hy.trans hyN) hq]
    exact Finset.le_sup'_of_le _ (Finset.mem_Icc.mpr ⟨hy, hyN⟩)
      (Finset.le_sup' (fun b =>
        |chebyshevProgressionSum y q b -
          Chebyshev.psi (y : ℝ) / (q.totient : ℝ)|)
        (show b ∈ coprimeResidues q from hb))
  have haE : |P a - c| ≤ E := by
    have hamem : a % q ∈ R := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt a hq), (hmod a).mpr ha⟩
    simpa only [P, chebyshevProgressionSum, Nat.mod_mod]
      using hE (a % q) hamem
  have hmass : (∑ b ∈ R, P b) =
      ∑ n ∈ (Finset.Icc 1 y).filter (fun n => Nat.Coprime n q),
        (ArithmeticFunction.vonMangoldt n : ℝ) := by
    calc
      _ = ∑ b ∈ R, ∑ n ∈ (Finset.Icc 1 y).filter (fun n => n % q = b),
          (ArithmeticFunction.vonMangoldt n : ℝ) := by
        apply Finset.sum_congr rfl
        intro b hb
        have hbq : b < q := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        simp only [P, chebyshevProgressionSum, Nat.mod_eq_of_lt hbq]
      _ = ∑ n ∈ (Finset.Icc 1 y).filter (fun n => n % q ∈ R),
          (ArithmeticFunction.vonMangoldt n : ℝ) :=
        Finset.sum_fiberwise_eq_sum_filter _ _ _ _
      _ = _ := by
        congr 1
        ext n
        simp [R, coprimeResidues, Nat.mod_lt n hq, hmod]
  have hraw : fullDiscrepancy
      (∑ n ∈ Finset.Icc 1 y,
        Finsupp.single n ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) q a =
        ((P a - (∑ b ∈ R, P b) / (q.totient : ℝ) : ℝ) : ℂ) := by
    rw [fullDiscrepancy_sample, hmass]
    simp only [P, chebyshevProgressionSum,
      Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_div,
      Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_sum,
      Complex.ofReal_natCast, apply_ite Complex.ofReal, Complex.ofReal_zero]
  have hcenter : P a - (∑ b ∈ R, P b) / (q.totient : ℝ) =
      (P a - c) - (∑ b ∈ R, (P b - c)) / (q.totient : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp
    ring
  rw [hraw, Complex.norm_real, Real.norm_eq_abs, hcenter]
  calc
    _ ≤ |P a - c| + |(∑ b ∈ R, (P b - c)) / (q.totient : ℝ)| := abs_sub _ _
    _ ≤ E + (R.card : ℝ) * E / (q.totient : ℝ) := by
      apply add_le_add haE
      rw [abs_div, abs_of_pos hφ]
      apply div_le_div_of_nonneg_right _ hφ.le
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (by simpa only [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_le_sum (fun b hb => hE b hb))
    _ = 2 * E := by
      rw [hcard]
      field_simp
      ring

open Classical in
/-- Joint prime-count discrepancy after partial summation, with the full
contribution of higher prime powers at each modulus. -/
theorem primeIndicator_interval_le_centeredMaximum
    (L N : ℕ) (hL : 3 ≤ L) (hLN : L ≤ N) (S : Finset ℕ) (a : ℕ → ℕ)
    (hq : ∀ q ∈ S, 0 < q) (ha : ∀ q ∈ S, Nat.Coprime (a q) q) :
    (∑ q ∈ S, ‖fullDiscrepancy
      (∑ n ∈ Finset.Icc L N,
        Finsupp.single n (if n.Prime then (1 : ℂ) else 0)) q (a q)‖) ≤
      (4 * (∑ q ∈ S, maxCenteredProgressionDiscrepancyUpTo N q) +
        4 * (S.card : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) /
          Real.log (L : ℝ) := by
  let E (q : ℕ) := maxCenteredProgressionDiscrepancyUpTo N q
  let B : ℝ := 4 * (∑ q ∈ S, E q) +
    4 * (S.card : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
  let K : ℕ := N + 1 - L
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hB : 0 ≤ B := by
    have hsum : 0 ≤ ∑ q ∈ S, E q := Finset.sum_nonneg fun q _ =>
      maxCenteredProgressionDiscrepancyUpTo_nonneg N q
    have hlog := Real.log_nonneg hN1
    dsimp only [B]
    positivity
  have herror (T : Finset ℕ) (hT : T ⊆ Finset.Ioc 0 N) (q : ℕ) (hq0 : 0 < q) :
      ‖fullDiscrepancy
        (∑ n ∈ T, Finsupp.single n (primePowerError n : ℂ)) q (a q)‖ ≤
        4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
    have hterm (n : ℕ) :
        ‖(if n % q = a q % q then (primePowerError n : ℂ) else 0) -
          (if Nat.Coprime n q then (primePowerError n : ℂ) else 0) /
            (q.totient : ℂ)‖ ≤ 2 * primePowerError n := by
      have hnorm : ‖(primePowerError n : ℂ)‖ = primePowerError n :=
        Complex.norm_of_nonneg (primePowerError_nonneg n)
      have hfirst : ‖if n % q = a q % q then (primePowerError n : ℂ) else 0‖ ≤
          primePowerError n := by
        split_ifs
        · exact hnorm.le
        · simpa only [norm_zero] using primePowerError_nonneg n
      have hsecond : ‖if Nat.Coprime n q then (primePowerError n : ℂ) else 0‖ ≤
          primePowerError n := by
        split_ifs
        · exact hnorm.le
        · simpa only [norm_zero] using primePowerError_nonneg n
      calc
        _ ≤ primePowerError n + primePowerError n / (q.totient : ℝ) := by
          apply (norm_sub_le _ _).trans
          rw [norm_div, Complex.norm_natCast]
          exact add_le_add hfirst
            (div_le_div_of_nonneg_right hsecond (Nat.cast_nonneg _))
        _ ≤ 2 * primePowerError n := by
          linarith only [div_le_self (primePowerError_nonneg n) hφ]
    rw [fullDiscrepancy_sample]
    calc
      _ ≤ ∑ n ∈ T, 2 * primePowerError n :=
        norm_sum_le_of_le _ (fun n _ => hterm n)
      _ = 2 * ∑ n ∈ T, primePowerError n := (Finset.mul_sum ..).symm
      _ ≤ 2 * (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_primePowerError_le T (N : ℝ) hN1 (by simpa only [Nat.floor_natCast] using hT)
      _ = _ := by ring
  have hsplit (T : Finset ℕ) (q : ℕ) :
      fullDiscrepancy
        (∑ n ∈ T, Finsupp.single n
          (if n.Prime then (Real.log (n : ℝ) : ℂ) else 0)) q (a q) =
      fullDiscrepancy
        (∑ n ∈ T, Finsupp.single n ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
          q (a q) -
      fullDiscrepancy
        (∑ n ∈ T, Finsupp.single n (primePowerError n : ℂ)) q (a q) := by
    simp only [fullDiscrepancy_sample, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _hn
    rw [primePowerError_eq]
    simp only [Complex.ofReal_sub, apply_ite Complex.ofReal, Complex.ofReal_zero]
    split_ifs <;> ring
  have hprefix (k : ℕ) (hk : k ≤ K) :
      (∑ q ∈ S, ‖fullDiscrepancy
        (∑ n ∈ Finset.Ico L (L + k), Finsupp.single n
          (if n.Prime then (Real.log (n : ℝ) : ℂ) else 0)) q (a q)‖) ≤ B := by
    by_cases hk0 : k = 0
    · subst k
      simpa only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty,
        fullDiscrepancy, progressionMass, reducedMass, Finsupp.support_zero,
        zero_div, sub_self, norm_zero, Finset.sum_const_zero] using hB
    let V : ℕ := L + k - 1
    have hLV : L ≤ V := by dsimp [V]; omega
    have hVN : V ≤ N := by dsimp [V, K] at *; omega
    have hclosed : Finset.Ico L (L + k) = Finset.Icc L V := by
      ext n
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      dsimp only [V]
      omega
    have hT : Finset.Ico L (L + k) ⊆ Finset.Ioc 0 N := by
      intro n hn
      obtain ⟨hnL, hnV⟩ := Finset.mem_Icc.mp (hclosed ▸ hn)
      exact Finset.mem_Ioc.mpr ⟨by omega, hnV.trans hVN⟩
    have hpoint (q : ℕ) (hqS : q ∈ S) :
        ‖fullDiscrepancy
          (∑ n ∈ Finset.Ico L (L + k), Finsupp.single n
            (if n.Prime then (Real.log (n : ℝ) : ℂ) else 0)) q (a q)‖ ≤
          4 * E q + 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
      have hdisj : Disjoint (Finset.Icc 1 (L - 1)) (Finset.Icc L V) := by
        apply Finset.disjoint_left.mpr
        intro n hn hm
        simp only [Finset.mem_Icc] at hn hm
        omega
      have hunion : Finset.Icc 1 (L - 1) ∪ Finset.Icc L V = Finset.Icc 1 V := by
        ext n
        simp only [Finset.mem_union, Finset.mem_Icc]
        omega
      have hsub : fullDiscrepancy
          (∑ n ∈ Finset.Ico L (L + k),
            Finsupp.single n ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) q (a q) =
          fullDiscrepancy
            (∑ n ∈ Finset.Icc 1 V,
              Finsupp.single n ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) q (a q) -
          fullDiscrepancy
            (∑ n ∈ Finset.Icc 1 (L - 1),
              Finsupp.single n ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) q (a q) := by
        simp only [hclosed, fullDiscrepancy_sample]
        rw [← hunion, Finset.sum_union hdisj]
        simp
      have hLambda : ‖fullDiscrepancy
          (∑ n ∈ Finset.Ico L (L + k),
            Finsupp.single n ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) q (a q)‖ ≤
          4 * E q := by
        rw [hsub]
        exact (norm_sub_le _ _).trans
          ((add_le_add
            (vonMangoldt_prefix_discrepancy_le_centeredMaximum N V q (a q)
              (by omega) hVN (hq q hqS) (ha q hqS))
            (vonMangoldt_prefix_discrepancy_le_centeredMaximum N (L - 1) q (a q)
              (by omega) (by omega) (hq q hqS) (ha q hqS))).trans_eq (by dsimp [E]; ring))
      rw [hsplit]
      exact (norm_sub_le _ _).trans (add_le_add hLambda (herror _ hT q (hq q hqS)))
    calc
      _ ≤ ∑ q ∈ S, (4 * E q + 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) :=
        Finset.sum_le_sum hpoint
      _ = B := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, nsmul_eq_mul, B]
        ring
  have hinterval : Finset.Ico L (L + K) = Finset.Icc L N := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    dsimp [K]
    omega
  have hparts := sum_weighted_prime_interval_discrepancy_le_of_log_prefix
    S 0 a L K (by omega) B (fun k hk => by
      simpa only [pow_zero, one_mul] using hprefix k hk)
  simpa only [pow_zero, one_mul, hinterval, B, E] using hparts

end PrimeGap186
