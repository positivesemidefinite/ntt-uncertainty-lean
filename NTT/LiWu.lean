import NTT.SparseWeakDescartes
import NTT.PITProbability
import NTT.RandomizedPrimeTest

namespace NTT.PIT
open Finset MvPolynomial
open scoped BigOperators

/-- Acceptance probability of the original test with a fixed pair of primes. -/
noncomputable def fixedAcceptance {q p n k : ℕ} [Fact q.Prime] [Fact p.Prime]
    (P : Input n k) (γ : ZMod p) :=
  avg fun v : Fin n → ZMod q => avg fun r : Fin q =>
    avg fun u : Fin n → ZMod p => ind (P.Accepts v γ r u)

private theorem choose_count (k d : ℕ) : k*d + k.choose 2*(2*d) = d*k^2 := by
  cases k with
  | zero => simp
  | succ k =>
    have H := Nat.add_one_mul_choose_eq k 1
    simp only [Nat.choose_one_right] at H
    change (k+1)*d + (k+1).choose 2*(2*d) = d*(k+1)^2
    rw [← mul_assoc, ← H]
    ring

private theorem fixedSoundness_of_rootCount {p q n k d w : ℕ}
    [hq : Fact q.Prime] [Fact p.Prime] (P : Input n k)
    (hc : P.Condensed) (hd : P.DegreeLE d) (hh : P.HeightLE w)
    (hw : 2 ≤ w) (hsize : 2*k*w < q) (γ : ZMod p) (hγ : IsPrimitiveRoot γ q)
    (hP : ¬ P.RealZero) (R : ℝ) (hR : 0 ≤ R)
    (hroots : ∀ (α : Fin k → Fin q) (b : Fin k → ℤ), Function.Injective α →
      (∃ j, b j ≠ 0) → (∀ j, |(b j : ℝ)| ≤ w) →
      (subgroupRootCount p q (place α b) : ℝ) ≤ R) :
    fixedAcceptance (q := q) P γ ≤ d*(k:ℝ)^2/q + d/(p:ℝ) + R/q := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, P.f j ≠ 0 := by
    by_contra! h
    exact hP (P.realZero_of_coefficients_zero h)
  obtain ⟨m, hmj⟩ : ∃ m, (P.f j).coeff m ≠ 0 := by
    by_contra! h
    apply hj
    ext m
    simp [h]
  have hk : 0 < k := by have := j.isLt; omega
  have hwq : w < q := by nlinarith
  let B := (d:ℝ)/p + R/q
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpoint (v : Fin n → ZMod q) :
      (avg fun r : Fin q => avg fun u : Fin n → ZMod p => ind (P.Accepts v γ r u)) ≤
      ind (eval v (P.separationPoly q) = 0) + B := by
    by_cases hv : eval v (P.separationPoly q) = 0
    · rw [ind_of_true hv]
      have hle : (avg fun r : Fin q => avg fun u : Fin n → ZMod p =>
          ind (P.Accepts v γ r u)) ≤ 1 := by
        calc
          _ ≤ avg fun _ : Fin q => avg fun _ : Fin n → ZMod p => (1:ℝ) :=
            avg_mono fun r => avg_mono fun u => by simp [ind]; split <;> norm_num
          _ = 1 := by simp only [avg_const]
      linarith
    · rw [ind_of_false hv, zero_add]
      let α := exponentIndex P v
      let b (i : Fin k) := (P.f i).coeff m
      let c := place α b
      have hα := exponentIndex_injective P v hv
      have hcoeff (i : Fin k) : |(b i : ℝ)| ≤ w := by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact_mod_cast (hh.1 i).1 m
      have hr := hroots α b hα ⟨j,hmj⟩ hcoeff
      have hr' : (avg fun r : Fin q => ind (NTT.evalVec γ (fun i => (c i : ZMod p)) r = 0)) ≤ R/q := by
        rw [avg_ind, Fintype.card_fin, ← subgroupRootCount_eq hγ c]
        exact div_le_div_of_nonneg_right hr (by positivity)
      have hlocal (r : Fin q) :
          (avg fun u : Fin n → ZMod p => ind (P.Accepts v γ r u)) ≤
          (d:ℝ)/p + ind (NTT.evalVec γ (fun i => (c i : ZMod p)) r = 0) := by
        have hden := P.good_denominators hv
        have he (u : Fin n → ZMod p) : P.Accepts v γ r u ↔ eval u (P.queryPoly v γ r) = 0 := by
          simp [Input.Accepts, hden]
        simp_rw [he]
        by_cases hz : P.queryPoly v γ r = 0
        · have hz' : NTT.evalVec γ (fun i => (c i : ZMod p)) r = 0 := by
            rw [← coeff_queryPoly_eq_evalVec P v γ r m hv, hz, coeff_zero]
          simp [hz, hz', ind_of_true, avg_const]
          positivity
        · exact (eval_zero_bound hz (P.queryPoly_degree_le hd ..)).trans
            (le_add_of_nonneg_right (by unfold ind; split <;> norm_num))
      have H := avg_mono hlocal
      rw [avg_add, avg_const] at H
      exact H.trans (add_le_add le_rfl hr')
  have hs := eval_zero_bound (P.separationPoly_ne_zero hh hc hwq) (P.separationPoly_degree hd)
  rw [choose_count] at hs
  push_cast at hs
  have ha := avg_mono hpoint
  rw [avg_add, avg_const] at ha
  change fixedAcceptance (q := q) P γ ≤ _ at ha
  dsimp [B] at ha
  linarith

/-- The height-dependent fixed-prime Li–Wu estimate, equation LWsound1. -/
theorem liWu_soundness {p q n k d w : ℕ} [hq : Fact q.Prime] [hp : Fact p.Prime]
    (hpq : q ∣ p-1) (P : Input n k) (hc : P.Condensed) (hd : P.DegreeLE d)
    (hh : P.HeightLE w) (hw : 2 ≤ w) (hsize : 2*k*w < q) (γ : ZMod p)
    (hγ : IsPrimitiveRoot γ q) (hP : ¬ P.RealZero) :
    fixedAcceptance (q := q) P γ ≤ d*(k:ℝ)^2/q + d/(p:ℝ) + 1/q +
      ((q:ℝ)-1)/(2*q*Real.log p) * Real.log (q*k*(w:ℝ)^2/(q-1)) := by
  classical
  have hk : 0 < k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    subst k
    exact hP (P.realZero_of_coefficients_zero fun i => i.elim0)
  have hkq : k < q := by nlinarith
  have hq1 : 1 < (q:ℝ) := by exact_mod_cast hq.out.one_lt
  have hq0 : 0 < (q:ℝ) := by positivity
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hpL := Real.log_pos hp1
  let B := (q:ℝ)*k*w^2/(q-1)
  have hB : 1 ≤ B := by
    apply (le_div_iff₀ (by linarith : 0 < (q:ℝ)-1)).2
    have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have hw1 : 1 ≤ (w:ℝ)^2 := by
      have h : 2 ≤ (w:ℝ) := by exact_mod_cast hw
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hk1 hw1) hq0.le]
  let R := 1 + ((q:ℝ)-1)/(2*Real.log p) * Real.log B
  have hRq : 0 ≤ R := by dsimp [R]; positivity [sub_nonneg.mpr hq1.le, Real.log_nonneg hB]
  have H := fixedSoundness_of_rootCount P hc hd hh hw hsize γ hγ hP R hRq (by
    rintro α b hα ⟨j,hj⟩ hb
    let c := place α b
    have h := weakDescartes hpq c (place_ne_zero hα hj) (place_has_zero hkq α b)
    have hsum : ∑ i, (c i : ℝ)^2 = ∑ j, (b j : ℝ)^2 :=
      place_sum hα b (fun _ z => (z:ℝ)^2) (by simp)
    rw [hsum] at h
    have hbw : ∑ j, (b j : ℝ)^2 ≤ k*(w:ℝ)^2 := calc
      _ ≤ ∑ _j : Fin k, (w:ℝ)^2 := by
        apply sum_le_sum
        intro j _
        rw [← sq_abs (b j : ℝ)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb j) _
      _ = _ := by simp
    have hbs : 0 < ∑ j, (b j : ℝ)^2 := sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j, mem_univ _, sq_pos_of_ne_zero (by exact_mod_cast hj)⟩
    apply h.trans
    unfold R
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity [sub_nonneg.mpr hq1.le])
    apply Real.log_le_log (mul_pos (div_pos hq0 (by linarith)) hbs)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hbw hq0.le]) (by linarith))
  dsimp only [R, B] at H
  convert H using 1
  field_simp [hq0.ne', hpL.ne']
  ring

/-- Under the strict height condition the fixed-prime test satisfies LWsound2. -/
theorem liWu_soundness_half {p q n k d w : ℕ} [hq : Fact q.Prime] [hp : Fact p.Prime]
    (hpq : q ∣ p-1) (P : Input n k) (hc : P.Condensed) (hd : P.DegreeLE d)
    (hh : P.HeightLE w) (hw : 2 ≤ w) (hsize : 2*k*w < q) (γ : ZMod p)
    (hγ : IsPrimitiveRoot γ q) (hP : ¬ P.RealZero)
    (hsmall : (q:ℝ)*k*w^2 < (q-1)*p) :
    fixedAcceptance (q := q) P γ ≤ ((q:ℝ)-1)/(2*q) + d*(k:ℝ)^2/q + d/(p:ℝ) := by
  classical
  have hk : 0 < k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    subst k
    exact hP (P.realZero_of_coefficients_zero fun i => i.elim0)
  have hkq : k < q := by nlinarith
  have hodd := hq.out.odd_of_ne_two (by nlinarith : q ≠ 2)
  have hq1 : 1 < (q:ℝ) := by exact_mod_cast hq.out.one_lt
  have H := fixedSoundness_of_rootCount P hc hd hh hw hsize γ hγ hP (((q:ℝ)-1)/2)
    (by positivity [sub_nonneg.mpr hq1.le]) (by
    rintro α b hα ⟨j,hj⟩ hb
    have h := weakDescartes_half hodd hpq (place α b) (place_ne_zero hα hj)
      (place_has_zero hkq α b) (show (NTT.support (place α b)).card ≤ k by
        simpa using (card_le_card (place_support_subset α b)).trans card_image_le)
      (w:ℝ) (place_abs_le α hα b _ (by positivity) hb) hsmall
    have Hnat : 2*subgroupRootCount p q (place α b) ≤ q-1 := by omega
    have Hreal : 2*(subgroupRootCount p q (place α b):ℝ) ≤ (q-1 : ℕ) := by exact_mod_cast Hnat
    rw [Nat.cast_sub hq.out.one_le, Nat.cast_one] at Hreal
    linarith)
  convert H using 1
  ring

/-- Acceptance using independent uniform points of the two vector spaces and the subgroup. -/
noncomputable def liWuAcceptance {n k : ℕ} (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (P : Input n k) : ℝ :=
  avg fun v : Fin n → ZMod q => avg fun u : Fin n → ZMod p =>
    avg fun a : SubgroupSample q p => ind (acceptsPoint P p u v a)

private lemma liWuAcceptance_eq {p q n k : ℕ} [Fact p.Prime] [Fact q.Prime]
    (P : Input n k) {γ : ZMod p} (hγ : IsPrimitiveRoot γ q) :
    fixedAcceptance (q := q) P γ = liWuAcceptance p q P := by
  classical
  unfold fixedAcceptance liWuAcceptance
  congr 1
  funext v
  rw [avg_swap]
  congr 1
  funext u
  rw [← avg_equiv (sampleEquiv hγ) (fun a => ind (acceptsPoint P p u v a))]
  congr 1
  funext r
  congr 1
  unfold Input.Accepts acceptsPoint
  congr 1
  apply propext
  change eval u (P.queryPoly v γ r) = 0 ↔
    ∑ j, eval u (Input.red p (P.f j)) * (γ^r.val)^(P.exponent v j).val = 0
  simp [Input.queryPoly, map_sum, pow_mul, mul_comm]

/-- Equations LWsound1 and LWsound2 for the subgroup-sampled Li–Wu test. -/
theorem liWu_test {p q n k : ℕ} [hq : Fact q.Prime] [hp : Fact p.Prime]
    (hpq : q ∣ p-1) (P : Input n k) (hc : P.Condensed) (d w : ℝ)
    (hd : ∀ j, ((P.f j).totalDegree : ℝ) ≤ d ∧ ((P.g j).totalDegree : ℝ) ≤ d ∧
      ((P.h j).totalDegree : ℝ) ≤ d)
    (hh : (∀ j, (∀ m, |(((P.f j).coeff m : ℤ) : ℝ)| ≤ w) ∧
      (∀ m, |(((P.h j).coeff m : ℤ) : ℝ)| ≤ w)) ∧ ∀ i j, i ≠ j →
      ∀ m, |(((P.cross i j).coeff m : ℤ) : ℝ)| ≤ w)
    (hw : 2 ≤ w) (hsize : 2*(k:ℝ)*w < q) (hP : ¬ P.RealZero) :
    liWuAcceptance p q P ≤ d*(k:ℝ)^2/q + d/p + 1/q +
      ((q:ℝ)-1)/(2*q*Real.log p) * Real.log ((q:ℝ)*k*w^2/(q-1)) ∧
    ((q:ℝ)*k*w^2 < (q-1)*p →
      liWuAcceptance p q P ≤ ((q:ℝ)-1)/(2*q) + d*(k:ℝ)^2/q + d/p) := by
  obtain ⟨γ,hγ⟩ := exists_generator hpq
  rw [← liWuAcceptance_eq P hγ]
  have hk : 0 < k := by
    by_contra! h
    obtain rfl : k = 0 := by omega
    exact hP (P.realZero_of_coefficients_zero fun i => i.elim0)
  have hwfloor := Nat.floor_le (show 0 ≤ w by linarith)
  have hdfloor := Nat.floor_le ((Nat.cast_nonneg _).trans (hd ⟨0,hk⟩).1)
  have h2 : 2 ≤ ⌊w⌋₊ := Nat.le_floor (by simpa using hw)
  have hqf : 2*k*⌊w⌋₊ < q := by
    exact_mod_cast (mul_le_mul_of_nonneg_left hwfloor
      (show 0 ≤ (2:ℝ)*k by positivity)).trans_lt hsize
  have hhf {a : ℤ} (ha : |(a:ℝ)| ≤ w) : a.natAbs ≤ ⌊w⌋₊ := by
    apply Nat.le_floor
    simpa [← Int.cast_natCast (R:=ℝ), Int.natCast_natAbs] using ha
  have hh' : P.HeightLE ⌊w⌋₊ := ⟨fun j => ⟨fun m => hhf ((hh.1 j).1 m),
    fun m => hhf ((hh.1 j).2 m)⟩, fun i j hij m => hhf (hh.2 i j hij m)⟩
  have hd' : P.DegreeLE ⌊d⌋₊ := fun j =>
    ⟨Nat.le_floor (hd j).1, Nat.le_floor (hd j).2.1, Nat.le_floor (hd j).2.2⟩
  have hqpos : (0:ℝ) < q := by exact_mod_cast hq.out.pos
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have hfwpos : (0:ℝ) < ⌊w⌋₊ := by exact_mod_cast (show 0 < ⌊w⌋₊ by omega)
  have hq1 : (1:ℝ) < q := by exact_mod_cast hq.out.one_lt
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hlog := Real.log_pos hp1
  have hmono : (q:ℝ)*k*(⌊w⌋₊:ℝ)^2 ≤ (q:ℝ)*k*w^2 := by gcongr
  constructor
  · apply (liWu_soundness hpq P hc hd' hh' h2 hqf γ hγ hP).trans
    gcongr
  · intro hsmall
    apply (liWu_soundness_half hpq P hc hd' hh' h2 hqf γ hγ hP (hmono.trans_lt hsmall)).trans
    gcongr

end NTT.PIT
