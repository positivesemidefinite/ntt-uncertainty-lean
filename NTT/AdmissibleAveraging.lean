import NTT.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Infinitely many prime orders have sufficiently many admissible characteristics. -/

namespace NTT

open Filter Finset Real
open scoped BigOperators Topology

/-- At scale `x = Q^4`, Bombieri--Vinogradov permits every modulus up to `Q`. -/
private theorem eventually_fourth_cutoff : ∀ᶠ Q : ℕ in atTop,
    (Q : ℝ) ≤ sqrt ((Q : ℝ)^4) / (log ((Q : ℝ)^4))^7 := by
  have H := (isLittleO_log_rpow_rpow_atTop 7 (show (0:ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < 1/4^7 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually H, eventually_ge_atTop 2] with Q h hQ
  have hQ' : (1:ℝ) < Q := by exact_mod_cast hQ
  have hlog := log_pos hQ'
  simp only [Real.rpow_one, Real.norm_of_nonneg (by positivity : 0 ≤ (Q:ℝ))] at h
  rw [show (Q : ℝ)^4 = ((Q : ℝ)^2)^2 by ring, Real.sqrt_sq (by positivity), Real.log_pow,
    Real.log_pow]
  apply (le_div_iff₀ (by positivity)).mpr
  have bound : (2 * (2 * Real.log (Q : ℝ)))^7 ≤ (Q : ℝ) := by
    norm_num [abs_of_pos hlog] at h
    linear_combination 16384 * h
  calc
    _ ≤ (Q : ℝ) * Q := by gcongr; exact bound
    _ = _ := by ring

/-- A fixed exceptional set cannot contain all primes in a large interval.
We use the BV estimate with log saving two and the elementary Chebyshev bound
for the number of primes in that interval. -/
theorem infinite_manyPrimes_of_average
    (error : ℕ → ℕ → ℝ) (hpos : ∀ X q, 0 ≤ error X q)
    (hBV2 : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ,
      (Q : ℝ) ≤ sqrt X / (log X)^7 →
      ∑ q ∈ Finset.Icc 1 Q, error X q ≤ D*X/(log X)^2)
    (hcount : ∀ᶠ N : ℕ in atTop, (N:ℝ) / Real.log N ≤
      (((Finset.Icc N (100*N)).filter Nat.Prime).card : ℝ))
    (hlocal : ∀ᶠ q : ℕ in atTop, q.Prime → ∀ X : ℕ, q^4 ≤ X →
      error X q ≤ (q : ℝ)^3/8 → ManyPrimes q) :
    {q : ℕ | q.Prime ∧ ManyPrimes q}.Infinite := by
  classical
  obtain ⟨D, hD, hBV⟩ := hBV2
  obtain ⟨Nbv, hbv⟩ := eventually_atTop.mp hBV
  obtain ⟨Ncut, hcut⟩ := eventually_atTop.mp eventually_fourth_cutoff
  obtain ⟨Nloc, hloc⟩ := eventually_atTop.mp hlocal
  apply Set.infinite_of_forall_exists_gt
  intro L
  have hlarge : ∀ᶠ N : ℕ in atTop, 8 * D * 100^4 < log (N:ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  obtain ⟨N, hN, hpcount, hlog⟩ := (show ∀ᶠ N : ℕ in atTop,
      max (max L Nloc) (max Ncut Nbv) + 2 ≤ N ∧ _ ∧ _ from
      (eventually_ge_atTop _).and (hcount.and hlarge)).exists
  let Q := 100*N
  let X := Q^4
  let S := (Finset.Icc N Q).filter Nat.Prime
  have hN2 : 2 ≤ N := by omega
  have hNpos : 0 < (N:ℝ) := by positivity
  have hLN : 0 < log (N:ℝ) := log_pos (by exact_mod_cast hN2)
  have hNQ : N ≤ Q := by dsimp [Q]; omega
  have hQX : Q ≤ X := Nat.le_self_pow (by decide) Q
  have ht := hbv X (by omega) Q (by
    simpa [X] using hcut Q (by omega))
  have hlogX : log (N:ℝ) ≤ log X := Real.log_le_log hNpos (by exact_mod_cast hNQ.trans hQX)
  have hS : S ⊆ Icc 1 Q := by
    intro q hq
    have := (mem_Icc.mp (mem_filter.mp hq).1)
    exact mem_Icc.mpr ⟨by omega, this.2⟩
  have hex : ∃ q ∈ S, error X q ≤ (q:ℝ)^3 / 8 := by
    by_contra! h
    have lower : (N:ℝ)^3 / 8 * (N / log N) ≤ ∑ q ∈ Icc 1 Q, error X q := by
      calc
        _ ≤ (N:ℝ)^3 / 8 * (S.card:ℝ) := mul_le_mul_of_nonneg_left hpcount (by positivity)
        _ = ∑ _q ∈ S, (N:ℝ)^3 / 8 := by simp [mul_comm]
        _ ≤ ∑ q ∈ S, error X q := by
          apply sum_le_sum
          intro q hq
          refine le_trans ?_ (h q hq).le
          have hqn : N ≤ q := (mem_Icc.mp (mem_filter.mp hq).1).1
          gcongr
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => hpos _ _)
    have upper : (N:ℝ)^3 / 8 * (N / log N) ≤ D * (100 * N)^4 / (log N)^2 := by
      refine lower.trans (ht.trans ?_)
      have hden : 0 < (log (N : ℝ))^2 := by positivity
      have hd' : (log (N : ℝ))^2 ≤ (log X)^2 := by gcongr
      simpa only [X, Q, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using
        (div_le_div_of_nonneg_left (show 0 ≤ D * (X:ℝ) by positivity) hden hd')
    have hup := (le_div_iff₀ (sq_pos_of_pos hLN)).mp upper
    have aux : (N:ℝ)^3 / 8 * (N / log N) * (log N)^2 = (N:ℝ)^4 * log N / 8 := by
      field_simp
    rw [aux] at hup
    have hprod : (N:ℝ)^4 * (8 * D * 100^4) < (N:ℝ)^4 * log N :=
      mul_lt_mul_of_pos_left hlog (by positivity)
    nlinarith
  obtain ⟨q, hq, hd⟩ := hex
  obtain ⟨hqI,hqp⟩ := mem_filter.mp hq
  obtain ⟨hNq,hqQ⟩ := mem_Icc.mp hqI
  refine ⟨q, ⟨hqp, hloc q (by omega) hqp X (Nat.pow_le_pow_left hqQ _) hd⟩, by omega⟩

end NTT
