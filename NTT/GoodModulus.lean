import NTT.Basic
import NTT.GoodModulusAsymptotics
import PrimeGap176.Upstream.OrdinaryPrimeInterval

/-! Quantitative transfer of a maximal von Mangoldt discrepancy bound to the
number of admissible primes. The cost of higher prime powers is global and is
therefore uniform in the residue class. -/

namespace NTT

open Filter Finset PrimeGap186
open scoped BigOperators

private theorem manyPrimes_of_small_discrepancy {q N : ℕ} (hq : q.Prime) (hN : q^4 ≤ N)
    (hdisc : maxCenteredProgressionDiscrepancyUpTo N q ≤ (q : ℝ)^3/8)
    (hψ : (q : ℝ)^4 / 2 ≤ Chebyshev.psi (q^4 : ℕ))
    (hpow : 2 * Real.sqrt ((q:ℝ)^4) * Real.log ((q:ℝ)^4) ≤ (q:ℝ)^3/8) : ManyPrimes q := by
  classical
  have hq2 := hq.two_le
  have hn2 : 2 ≤ q^4 := by calc
    2 ≤ 2^4 := by decide
    _ ≤ q^4 := Nat.pow_le_pow_left hq2 4
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hlog := Real.log_pos (by exact_mod_cast hq.one_lt : (1:ℝ) < q)
  have hc : 1 ∈ coprimeResidues q := by simp [coprimeResidues, hq.one_lt]
  have hbound : |chebyshevProgressionSum (q^4) q 1 -
      Chebyshev.psi (q^4 : ℕ) / (q.totient : ℝ)| ≤ (q : ℝ)^3 / 8 := by
    refine le_trans ?_ hdisc
    rw [maxCenteredProgressionDiscrepancyUpTo_eq_sup_endpoint_residues (hn2.trans hN) hq.pos]
    exact Finset.le_sup'_of_le _ (Finset.mem_Icc.mpr ⟨hn2, hN⟩) (Finset.le_sup' (fun a =>
      |chebyshevProgressionSum (q^4) q a - Chebyshev.psi (q^4 : ℕ) / (q.totient : ℝ)|) hc)
  have hmain : (q : ℝ)^3 / 2 ≤ Chebyshev.psi (q^4 : ℕ) / (q.totient : ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hq.pos)).mpr
    calc
      _ ≤ ((q : ℝ)^3 / 2) * q := mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.totient_le q) (by positivity)
      _ = (q : ℝ)^4 / 2 := by ring
      _ ≤ _ := hψ
  let S := (Icc 1 (q^4)).filter (fun n => n % q = 1 % q)
  have hS : S ⊆ Ioc 0 ⌊((q : ℝ)^4)⌋₊ := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_Icc.mp (mem_filter.mp hn).1
    exact mem_Ioc.mpr ⟨hn1, by rw [← Nat.cast_pow, Nat.floor_natCast]; exact hn2⟩
  have hadd :
      chebyshevProgressionSum (q^4) q 1 =
        (∑ n ∈ S, primePowerError n) + ∑ p ∈ S.filter Nat.Prime, Real.log p := by
    conv_rhs => rhs; rw [sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    rw [primePowerError_eq]
    ring
  have hsub : S.filter Nat.Prime ⊆ admissiblePrimes q := by
    intro n hn
    obtain ⟨hnS, hnp⟩ := mem_filter.mp hn
    obtain ⟨hnI, hcong⟩ := mem_filter.mp hnS
    obtain ⟨hn1, hn2⟩ := mem_Icc.mp hnI
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hnp, (Nat.modEq_iff_dvd' hn1).mp hcong.symm⟩
  have hsum : ∑ p ∈ S.filter Nat.Prime, Real.log p ≤ (admissiblePrimes q).card * (4 * Real.log q) := by
    calc
      _ ≤ ∑ _p ∈ S.filter Nat.Prime, (4 * Real.log q) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hS', hPrime⟩ := mem_filter.mp hp
        have hle := (mem_Icc.mp (mem_filter.mp hS').1).2
        calc
          _ ≤ Real.log ((q : ℝ)^4) := Real.log_le_log (by exact_mod_cast hPrime.pos)
            (by exact_mod_cast hle)
          _ = _ := by simp
      _ = ((S.filter Nat.Prime).card : ℝ) * (4 * Real.log q) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) (by positivity)
  have hremove := (sum_primePowerError_le S ((q:ℝ)^4) (by exact_mod_cast (by omega : 1 ≤ q^4)) hS).trans hpow
  have hlow := (abs_le.mp hbound).1
  unfold ManyPrimes
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [hmain, hadd, hsum, hremove, hlow, pow_nonneg hqpos.le 3]

/-- A modulus satisfying the maximal discrepancy cutoff supplies the prime count
required in the NTT uncertainty and PIT theorems. -/
theorem eventually_manyPrimes_of_small_discrepancy :
    ∀ᶠ q : ℕ in atTop, q.Prime → ∀ N : ℕ, q^4 ≤ N →
      maxCenteredProgressionDiscrepancyUpTo N q ≤ (q : ℝ)^3/8 → ManyPrimes q := by
  filter_upwards [modulus_asymptotics] with q hq
  intro hp N hN hD
  exact manyPrimes_of_small_discrepancy hp hN hD hq.1 hq.2

end NTT
