import NTT.PITSparse
import NTT.PITProbability
import NTT.Approximate
import NTT.PITSemantics

namespace NTT.PIT
open Finset MvPolynomial
open scoped BigOperators

theorem soundness_of_uncertainty {q n k d w : ℕ} [hq : Fact q.Prime]
    (P : Input n k) (hm : ManyPrimes q) (hc : P.Condensed)
    (hd : P.DegreeLE d) (hh : P.HeightLE w) (hw : 2 ≤ w) (hsize : 2*k*w < q)
    (γ : (p : ℕ) → ZMod p)
    (hfourier : ∀ c : Fin q → ℤ, c ≠ 0 → (NTT.support c).card < q →
      (∑ i, |(c i : ℝ)|) ≤ k*w → zeroProb γ c ≤ fourierError q (k*w))
    (hP : ¬ P.RealZero) :
    acceptance (q := q) P γ ≤ (k:ℝ)*d/q + 2*d*(k.choose 2)/q +
      d/((q:ℝ)+1) + 1/q + 32*((q:ℝ)-1)*Real.log (k*w)/(q:ℝ)^4 := by
  classical
  letI := primeSample_nonempty hq.out hm
  obtain ⟨j,hj⟩ : ∃ j, P.f j ≠ 0 := by
    by_contra! h
    exact hP (P.realZero_of_coefficients_zero h)
  obtain ⟨m, hmj⟩ : ∃ m, (P.f j).coeff m ≠ 0 := by
    by_contra! h
    apply hj
    ext m
    simp [h]
  have hk : 0 < k := by have := j.isLt; omega
  have hkq : k < q := by nlinarith
  have hwq : w < q := by nlinarith
  have hfourier' : 0 ≤ fourierError q ((k:ℝ)*w) := by
    have hkw : 1 ≤ (k:ℝ)*w := by exact_mod_cast (by nlinarith : 1 ≤ k*w)
    have hqm : 0 ≤ (q:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hq.out.one_le)
    unfold fourierError
    positivity [Real.log_nonneg hkw]
  let B := (d:ℝ)/((q:ℝ)+1) + fourierError q (k*w)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpoint (v : Fin n → ZMod q) :
      (avg fun p : PrimeSample q => avg fun r : Fin q => avg fun u : Fin n → ZMod p.val =>
        ind (P.Accepts v (γ p.val) r u)) ≤ ind (eval v (P.separationPoly q) = 0) + B := by
    by_cases hv : eval v (P.separationPoly q) = 0
    · rw [ind_of_true hv]
      have hle : (avg fun p : PrimeSample q => avg fun r : Fin q => avg fun u : Fin n → ZMod p.val =>
          ind (P.Accepts v (γ p.val) r u)) ≤ 1 := by
        calc
          _ ≤ avg fun p : PrimeSample q => avg fun r : Fin q => avg fun _ : Fin n → ZMod p.val => (1:ℝ) :=
            avg_mono fun p => avg_mono fun r => avg_mono fun u => by simp [ind]; split <;> norm_num
          _ = 1 := by simp only [avg_const]
      linarith
    · rw [ind_of_false hv, zero_add]
      let a := exponentIndex P v
      let b (i : Fin k) := (P.f i).coeff m
      let c := place a b
      have ha := exponentIndex_injective P v hv
      have hc' : c ≠ 0 := place_ne_zero ha hmj
      have hcs : (NTT.support c).card < q :=
        (Finset.card_le_card (place_support_subset a b)).trans_lt
          (Finset.card_image_le.trans_lt (by simpa using hkq))
      have hcl : (∑ i, |(c i : ℝ)|) ≤ (k:ℝ)*w := by
        rw [show (∑ i, |(c i : ℝ)|) = ∑ j, |(b j : ℝ)| from
          place_sum ha b (fun _ z => |(z : ℝ)|) (by simp)]
        calc
          _ ≤ ∑ _ : Fin k, (w:ℝ) := by
            apply sum_le_sum
            intro i _
            rw [← Int.cast_abs, ← Nat.cast_natAbs]
            exact_mod_cast (hh.1 i).1 m
          _ = _ := by simp
      have localBound (p : PrimeSample q) (r : Fin q) :
          (avg fun u : Fin n → ZMod p.val => ind (P.Accepts v (γ p.val) r u)) ≤
          (d:ℝ)/((q:ℝ)+1) + ind (NTT.evalVec (γ p.val) (fun i => (c i : ZMod p.val)) r = 0) := by
        have hden := P.good_denominators hv
        have he (u : Fin n → ZMod p.val) : P.Accepts v (γ p.val) r u ↔ eval u (P.queryPoly v (γ p.val) r) = 0 := by
          simp [Input.Accepts, hden]
        simp_rw [he]
        by_cases hz : P.queryPoly v (γ p.val) r = 0
        · have hz' : NTT.evalVec (γ p.val) (fun i => (c i : ZMod p.val)) r = 0 := by
            rw [← coeff_queryPoly_eq_evalVec P v (γ p.val) r m hv, hz, coeff_zero]
          simp [hz, hz', ind_of_true, avg_const]; positivity
        · have heval := eval_zero_bound hz (P.queryPoly_degree_le hd ..)
          have hmin : (q:ℝ)+1 ≤ p.val := by exact_mod_cast primeSample_ge p
          calc
            _ ≤ (d:ℝ)/p.val := heval
            _ ≤ d/((q:ℝ)+1) := by gcongr
            _ ≤ _ := le_add_of_nonneg_right (by unfold ind; split <;> norm_num)
      calc
        _ ≤ avg fun p : PrimeSample q => avg fun r : Fin q =>
            (d:ℝ)/((q:ℝ)+1) + ind (NTT.evalVec (γ p.val) (fun i => (c i : ZMod p.val)) r = 0) :=
          avg_mono fun p => avg_mono fun r => localBound p r
        _ = (d:ℝ)/((q:ℝ)+1) + zeroProb γ c := by simp only [avg_add, avg_const, zeroProb]
        _ ≤ B := add_le_add le_rfl (hfourier c hc' hcs hcl)
  have hs := eval_zero_bound (P.separationPoly_ne_zero hh hc hwq) (P.separationPoly_degree hd)
  have ha := (avg_mono hpoint)
  rw [avg_add, avg_const] at ha
  change acceptance (q := q) P γ ≤ _ at ha
  dsimp only [B, fourierError] at ha
  push_cast at hs
  rw [add_div, mul_comm ((k.choose 2 : ℕ) : ℝ) (2*d)] at hs
  linarith

/-- Soundness of the randomized-prime test for a nonzero exponential polynomial. -/
theorem one_query_soundness {q n k d w : ℕ} [hq : Fact q.Prime]
    (P : Input n k) (hm : ManyPrimes q) (hc : P.Condensed)
    (hd : P.DegreeLE d) (hh : P.HeightLE w) (hw : 2 ≤ w) (hsize : 2*k*w < q)
    (γ : (p : ℕ) → ZMod p) (hγ : ∀ p ∈ admissiblePrimes q, IsPrimitiveRoot (γ p) q)
    (hP : ¬ P.RealZero) :
    acceptance (q := q) P γ ≤ (k:ℝ)*d/q + 2*d*(k.choose 2)/q +
      d/((q:ℝ)+1) + 1/q + 32*((q:ℝ)-1)*Real.log (k*w)/(q:ℝ)^4 := by
  apply soundness_of_uncertainty P hm hc hd hh hw hsize γ _ hP
  intro c hc' hs hl
  have hk : 0 < k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    subst k
    exact hP (P.realZero_of_coefficients_zero fun i => i.elim0)
  have hw' : 2 ≤ (k:ℝ)*w := by exact_mod_cast (by nlinarith : 2 ≤ k*w)
  exact zeroProb_le_of_support hm _ γ c (NTT.approximate_uncertainty hq.out hm c hc' hs _ hw' hl γ hγ)

/-- Perfect completeness, with identity interpreted on the common real domain. -/
theorem one_query_completeness {q n k : ℕ} [Fact q.Prime] (P : Input n k)
    (hm : ManyPrimes q) (hc : P.Condensed) (γ : (p : ℕ) → ZMod p) (hz : P.RealZero) :
    acceptance (q := q) P γ = 1 :=
  completeness_of_coefficients_zero P hm γ (P.coefficients_zero_of_realZero hc hz)

end NTT.PIT
