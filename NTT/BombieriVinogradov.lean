import PrimeGap176.Upstream.OrdinaryDistribution
import NTT.BVInputs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! The maximal Bombieri–Vinogradov estimate with main term y/φ(q).
Each modulus can choose its own reduced residue and real endpoint. -/
namespace NTT

open Filter Finset Real PrimeGap186
open scoped BigOperators

private theorem floor_discrepancy {N q a : ℕ} {y : ℝ} (hy : 2 ≤ y) (hyN : y ≤ N)
    (hq : 0 < q) (ha : Nat.Coprime a q) :
    |chebyshevProgressionSum ⌊y⌋₊ q a - y / q.totient| ≤
      maxCenteredProgressionDiscrepancyUpTo N q +
      (|Chebyshev.psi (⌊y⌋₊ : ℕ) - (⌊y⌋₊ : ℕ)| + 1) / q.totient := by
  let m := ⌊y⌋₊
  have hm : 2 ≤ m := Nat.le_floor (by simpa using hy)
  have hmN : m ≤ N := Nat.floor_le_of_le hyN
  have har : a % q ∈ coprimeResidues q := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
    change Nat.gcd (a % q) q = 1
    rw [← Nat.gcd_rec q a, Nat.gcd_comm q a]
    exact ha
  have hdisc : |chebyshevProgressionSum m q a - Chebyshev.psi m / q.totient| ≤
      maxCenteredProgressionDiscrepancyUpTo N q := by
    rw [maxCenteredProgressionDiscrepancyUpTo_eq_sup_endpoint_residues (hm.trans hmN) hq]
    apply Finset.le_sup'_of_le _ (Finset.mem_Icc.mpr ⟨hm,hmN⟩)
    simpa [chebyshevProgressionSum] using Finset.le_sup'
      (s := coprimeResidues q) (f := fun b =>
        |chebyshevProgressionSum m q b - Chebyshev.psi m / q.totient|) har
  have hr : |(m : ℝ) - y| ≤ 1 := Nat.abs_floor_sub_le (by linarith)
  have hf : 0 ≤ (q.totient : ℝ) := by positivity
  calc
    _ ≤ |chebyshevProgressionSum m q a - Chebyshev.psi m / q.totient| +
        |Chebyshev.psi m / q.totient - y / q.totient| := abs_sub_le .. 
    _ ≤ _ := by
      apply add_le_add hdisc
      rw [← sub_div, abs_div, abs_of_nonneg hf]
      exact div_le_div_of_nonneg_right ((abs_sub_le (Chebyshev.psi m) (m:ℝ) y).trans
        (add_le_add_right hr _)) hf

private theorem log_pow_le_id (j : ℕ) :
    ∀ᶠ N : ℕ in atTop, (log (N : ℝ)) ^ j ≤ N := by
  have H := (isLittleO_log_rpow_rpow_atTop (j : ℝ) (by norm_num : (0:ℝ)<1)).eventuallyLE
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually H,
      eventually_ge_atTop (2:ℕ)] with N h hN
  have : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  simpa [Function.comp_def, Real.norm_eq_abs, abs_of_nonneg this, abs_of_nonneg (pow_nonneg this j)]
    using h

private theorem uniformBV_nat (j : ℕ)
    (pnt : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop, ∀ m ≤ N,
      |Chebyshev.psi (m : ℝ) - m| ≤ K * N / (log N)^(j+1))
    (tot : ∀ N : ℕ, 2 ≤ N → (∑ q ∈ Icc 1 N, ((q.totient : ℝ)⁻¹)) ≤ 4 * (1 + log N)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ,
      (Q : ℝ) ≤ sqrt N / (log N)^(j+5) →
      ∀ a : ℕ → ℕ, ∀ y : ℕ → ℝ, (∀ q ∈ Icc 1 Q, (a q).Coprime q) →
      (∀ q ∈ Icc 1 Q, 2 ≤ y q ∧ y q ≤ N) →
      (∑ q ∈ Icc 1 Q, |chebyshevProgressionSum ⌊y q⌋₊ q (a q) - y q / q.totient|) ≤
        C * N / (log N)^j := by
  obtain ⟨D,hD,hBV⟩ := all_cutoff_centered_BV j
  obtain ⟨K,hK,hpnt⟩ := pnt
  refine ⟨D + 8*(K+1), by positivity, ?_⟩
  have hL : ∀ᶠ N : ℕ in atTop, 1 ≤ log (N:ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hBV, hpnt, log_pow_le_id (j+1), hL, eventually_ge_atTop (2:ℕ)] with
    N hv hp hlarge hlog hN Q hQ a y ha hy
  have hNpos : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog0 : 0 < log (N:ℝ) := by linarith
  have hQN : Q ≤ N := by
    exact_mod_cast hQ.trans ((div_le_self (sqrt_nonneg _) (one_le_pow₀ hlog)).trans
      (sqrt_le_self_iff.mpr (Or.inr hNpos)))
  let E := (K+1)*N/(log N)^(j+1)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have herr (q : ℕ) (hq : q ∈ Icc 1 Q) :
      |Chebyshev.psi (⌊y q⌋₊ : ℕ) - (⌊y q⌋₊ : ℕ)| + 1 ≤ E := by
    have H := hp ⌊y q⌋₊ (Nat.floor_le_of_le (hy q hq).2)
    have h1 : 1 ≤ (N:ℝ) / (log N)^(j+1) :=
      (le_div_iff₀ (pow_pos hlog0 _)).mpr (by simpa using hlarge)
    calc
      _ ≤ K*N/(log N)^(j+1) + N/(log N)^(j+1) := add_le_add H h1
      _ = E := by dsimp [E]; ring
  have htot : (∑ q ∈ Icc 1 Q, ((q.totient : ℝ)⁻¹)) ≤ 8 * log N := by
    apply (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hQN) (by intros; positivity)).trans
    exact (tot _ hN).trans (by linarith)
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (maxCenteredProgressionDiscrepancyUpTo N q + E * ((q.totient:ℝ)⁻¹)) := by
      apply sum_le_sum
      intro q hq
      apply (floor_discrepancy (hy q hq).1 (hy q hq).2 (mem_Icc.mp hq).1 (ha q hq)).trans
      apply add_le_add_right
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (herr q hq) (by positivity)
    _ ≤ D * N / (log N)^j + E * (8 * log N) := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add (hv Q hQ) (mul_le_mul_of_nonneg_left htot hE)
    _ = _ := by dsimp [E]; rw [pow_succ]; field_simp

private theorem bv_small {A T x : ℝ} (hA : 0 < A) {b Q : ℕ} (a : ℕ → ℕ) (y : ℕ → ℝ)
    (hx : 2 ≤ x) (hT : x ≤ T) (hQ : (Q : ℝ) ≤ sqrt x / (log x)^b)
    (hy : ∀ q ∈ Icc 1 Q, 2 ≤ y q ∧ y q ≤ x) :
    (∑ q ∈ Icc 1 Q, |chebyshevProgressionSum ⌊y q⌋₊ q (a q) - y q / q.totient|) ≤
      (sqrt T / (log 2)^b * (Chebyshev.psi T + T) * (log T)^A) * x / (log x)^A := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < log x := log_pos (by linarith)
  have hT0 := hx0.trans_le hT
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  let M := sqrt T / (log 2)^b * (Chebyshev.psi T + T)
  have hQ' : (Q : ℝ) ≤ sqrt T / (log 2)^b := hQ.trans (by
    gcongr)
  have hm : 0 ≤ M := by dsimp [M]; positivity [Chebyshev.psi_nonneg T]
  have H : (∑ q ∈ Icc 1 Q, |chebyshevProgressionSum ⌊y q⌋₊ q (a q) - y q / q.totient|) ≤ M := calc
    _ ≤ ∑ _q ∈ Icc 1 Q, (Chebyshev.psi T + T) := by
      apply Finset.sum_le_sum
      intro q hq
      have hy' := hy q hq
      have hf : 1 ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hq).1
      have hψ : chebyshevProgressionSum ⌊y q⌋₊ q (a q) ≤ Chebyshev.psi T := by
        rw [Chebyshev.psi_eq_sum_Icc]
        apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
        exact (filter_subset _ _).trans (Icc_subset_Icc (by omega) (Nat.floor_mono (hy'.2.trans hT)))
      have hp0 : 0 ≤ chebyshevProgressionSum ⌊y q⌋₊ q (a q) :=
        sum_nonneg (fun _ _ => by positivity)
      have hd0 : 0 ≤ y q / q.totient := by positivity [hy'.1]
      calc
        _ ≤ |chebyshevProgressionSum ⌊y q⌋₊ q (a q)| + |y q / q.totient| := abs_sub .. 
        _ ≤ _ := by
          rw [abs_of_nonneg hp0, abs_of_nonneg hd0]
          exact add_le_add hψ ((div_le_self (by linarith [hy'.1]) hf).trans (hy'.2.trans hT))
    _ ≤ M := by
      simpa [M, mul_add] using mul_le_mul_of_nonneg_right hQ' (add_nonneg (Chebyshev.psi_nonneg T) hT0.le)
  refine H.trans ((le_div_iff₀ (rpow_pos_of_pos hL A)).mpr ?_)
  have hpow : (log x)^A ≤ (log T)^A := rpow_le_rpow hL.le (log_le_log hx0 hT) hA.le
  exact (mul_le_mul_of_nonneg_left hpow hm).trans
    (le_mul_of_one_le_right (mul_nonneg hm (rpow_nonneg (hL.le.trans (log_le_log hx0 hT)) _)) (by linarith))

private theorem bv_real_of_nat (A : ℝ) (hA : 0 < A) {j : ℕ} (hj : A ≤ j) {D : ℝ} (hD : 0 ≤ D)
    (hn : ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ, (Q : ℝ) ≤ sqrt N / (log N)^(j+5) →
      ∀ a : ℕ → ℕ, ∀ y : ℕ → ℝ, (∀ q ∈ Icc 1 Q, (a q).Coprime q) →
      (∀ q ∈ Icc 1 Q, 2 ≤ y q ∧ y q ≤ N) →
      (∑ q ∈ Icc 1 Q, |chebyshevProgressionSum ⌊y q⌋₊ q (a q) - y q / q.totient|) ≤ D*N/(log N)^j) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ Q : ℕ, (Q:ℝ) ≤ sqrt x / (log x)^(j+6) →
      ∀ a : ℕ → ℕ, ∀ y : ℕ → ℝ, (∀ q ∈ Icc 1 Q, (a q).Coprime q) →
      (∀ q ∈ Icc 1 Q, 2 ≤ y q ∧ y q ≤ x) →
      (∑ q ∈ Icc 1 Q, |chebyshevProgressionSum ⌊y q⌋₊ q (a q) - y q / q.totient|) ≤
        C * x / (log x)^A := by
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hn
  let T := max (N₀ : ℝ) (exp (2^(j+5)))
  let M := sqrt T / (log 2)^(j+6) * (Chebyshev.psi T + T) * (log T)^A
  let C := max (max M (2*D)) 1
  refine ⟨C, (by dsimp [C]; positivity), ?_⟩
  intro x hx Q hQ a y ha hy
  have hx0 : 0 < x := by linarith
  have hL : 0 < log x := log_pos (by linarith)
  by_cases hT : x ≤ T
  · have H := bv_small hA a y hx hT hQ hy
    refine H.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hx0.le) (by positivity))
    exact (le_max_left M (2*D)).trans (le_max_left _ _)
  · have hxT := lt_of_not_ge hT
    have hbig : (2 : ℝ)^(j+5) ≤ log x := by
      calc
        _ = log (exp ((2:ℝ)^(j+5))) := (log_exp _).symm
        _ ≤ _ := log_le_log (exp_pos _) ((le_max_right _ _).trans hxT.le)
    have hL1 : 1 ≤ log x := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hbig
    let N := ⌈x⌉₊
    have hNx : x ≤ N := Nat.le_ceil x
    have hNx' : (N : ℝ) ≤ 2*x := by
      have := Nat.ceil_lt_add_one hx0.le; dsimp [N]; linarith
    have hn0 : N₀ ≤ N := by
      exact_mod_cast (show (N₀:ℝ) ≤ N from (le_max_left _ _).trans (hxT.le.trans hNx))
    have hlogN : log (N:ℝ) ≤ 2 * log x := calc
      _ ≤ log (x^2) := log_le_log (hx0.trans_le hNx) (hNx'.trans (by nlinarith))
      _ = _ := by simp [log_pow]
    have hpow : (log N)^(j+5) ≤ (log x)^(j+6) := calc
      _ ≤ (2*log x)^(j+5) := pow_le_pow_left₀ (hL.le.trans (log_le_log hx0 hNx)) hlogN _
      _ ≤ _ := by
        rw [mul_pow, show j+6 = (j+5)+1 by omega, pow_succ (log x) (j+5), mul_comm ((log x)^(j+5))]
        exact mul_le_mul_of_nonneg_right hbig (pow_nonneg hL.le _)
    have hQ' : (Q:ℝ) ≤ sqrt N / (log N)^(j+5) := hQ.trans (by
      gcongr
      exact pow_pos (hL.trans_le (log_le_log hx0 hNx)) _)
    have H := hN₀ N hn0 Q hQ' a y ha (fun q hq => ⟨(hy q hq).1, (hy q hq).2.trans hNx⟩)
    have hpow' : (log x)^A ≤ (log N)^j := calc
      _ ≤ (log x)^(j:ℝ) := rpow_le_rpow_of_exponent_le hL1 hj
      _ ≤ _ := by rw [rpow_natCast]; gcongr
    refine H.trans ?_
    apply div_le_div₀ (by positivity) ?_ (rpow_pos_of_pos hL _) hpow'
    calc
      _ ≤ D*(2*x) := mul_le_mul_of_nonneg_left hNx' hD
      _ = (2*D)*x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hx0.le

/-- Bombieri–Vinogradov in the form of the paper. Uniform choices of residue
and real endpoint express the sum of the suprema over those choices. -/
theorem bombieriVinogradov (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ,
      Q ≤ sqrt x / (log x)^B →
      ∀ a : ℕ → ℕ, ∀ y : ℕ → ℝ, (∀ q ∈ Icc 1 ⌊Q⌋₊, (a q).Coprime q) →
      (∀ q ∈ Icc 1 ⌊Q⌋₊, 2 ≤ y q ∧ y q ≤ x) →
      (∑ q ∈ Icc 1 ⌊Q⌋₊, |chebyshevProgressionSum ⌊y q⌋₊ q (a q) - y q / q.totient|) ≤
        C * x / (log x)^A := by
  let j := ⌈A⌉₊
  obtain ⟨D, hD, hn⟩ := uniformBV_nat j (pnt_log_saving (j+1)) sum_inv_totient_le
  obtain ⟨C, hC, hbound⟩ := bv_real_of_nat A hA (Nat.le_ceil A) hD hn
  refine ⟨((j+6 : ℕ) : ℝ), C, by positivity, hC, ?_⟩
  intro x hx Q hQ
  apply hbound x hx ⌊Q⌋₊
  rw [rpow_natCast] at hQ
  by_cases h : 0 ≤ Q
  · exact (Nat.floor_le h).trans hQ
  · rw [Nat.floor_of_nonpos (le_of_not_ge h), Nat.cast_zero]
    positivity [Real.log_pos (show (1:ℝ) < x by linarith)]

end NTT
