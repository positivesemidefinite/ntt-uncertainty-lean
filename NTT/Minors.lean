import Mathlib.Analysis.Complex.ExponentialBounds
import NTT.ApproximateCore
import NTT.Chebotarev
import NTT.MinorBounds
import NTT.Basic

/-! # Approximate hyperinvertibility

The sample space consists of pairs of unordered subsets. Each subset is enumerated
in increasing order to define its determinant. A single set of good primes works
for every choice of primitive root, by counting the union of bad-root events. -/

namespace NTT

open Finset Polynomial
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

abbrev MinorIndex (q k : ℕ) :=
  {S : Finset (Fin q) // S.card = k} × {S : Finset (Fin q) // S.card = k}

def minorDet {q k : ℕ} (a : MinorIndex q k) {K : Type*} [CommRing K] (z : K) : K :=
  (Matrix.of fun i j : Fin k =>
    z ^ ((a.1.1.orderEmbOfFin a.1.2 i).val * (a.2.1.orderEmbOfFin a.2.2 j).val)).det

/-- Uniform probability of a nonsingular submatrix. -/
def minorSuccess {q k p : ℕ} (γ : ZMod p) : ℝ :=
  ((univ.filter fun a : MinorIndex q k => minorDet a γ ≠ 0).card : ℝ) /
    Fintype.card (MinorIndex q k)

/-- The single-minor bad-prime estimate, uniform in the primitive root. -/
theorem bad_primes_for_one_minor {q k : ℕ} (hq : q.Prime) (hk : 0 < k)
    (a : MinorIndex q k) :
    ∃ S : Finset ℕ, (S.card : ℝ) ≤ ((q - 1 : ℕ) : ℝ) * (k : ℝ) / 2 * Real.logb 2 k ∧
      ∀ p : ℕ, p.Prime → q ∣ p - 1 →
        (∃ γ : ZMod p, IsPrimitiveRoot γ q ∧ minorDet a γ = 0) → p ∈ S := by
  let R := (a.1.1.orderEmbOfFin a.1.2).toEmbedding
  let C := (a.2.1.orderEmbOfFin a.2.2).toEmbedding
  let D := minorPolynomial R C
  have he {K : Type} [CommRing K] (z : K) :
      (D.map (Int.castRingHom K)).eval z = minorDet a z := by
    simpa [D, R, C, minorDet, aeval_def, eval₂_eq_eval_map] using aeval_minorPolynomial R C z
  have kpos : 0 < (k : ℝ) := by exact_mod_cast hk
  let B := (k : ℝ) ^ ((k : ℝ) / 2)
  have hB : 1 ≤ B := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ k by omega)) (by positivity)
  have hn (z : ℂ) (hz : IsPrimitiveRoot z q) : (D.map (Int.castRingHom ℂ)).eval z ≠ 0 := by
    rw [he z]; exact chebotarev hq k R C z hz
  have hb (z : ℂ) (hz : IsPrimitiveRoot z q) : ‖(D.map (Int.castRingHom ℂ)).eval z‖ ≤ B := by
    rw [he z]
    apply norm_det_le_of_entries_norm_one hk
    intro i j
    simp [norm_pow, hz.norm'_eq_one hq.ne_zero]
  obtain ⟨S, hSc, hS⟩ := badPrimes hq D B hB hn hb
  refine ⟨S, ?_, ?_⟩
  · convert hSc using 1
    rw [Real.logb, Real.logb, Real.log_rpow kpos]
    ring
  · rintro p hp hd ⟨z, hz, hz'⟩
    exact hS p hp hd ⟨z, hz, (he z).trans hz'⟩

private theorem minor_error_bound {q k : ℕ} (hq : q.Prime) (hk : 0 < k)
    (hkq : k ≤ q) (hP : ManyPrimes q) :
    2 * (((q - 1 : ℕ) : ℝ) * (k : ℝ) / 2 * Real.logb 2 k) ≤
      ((admissiblePrimes q).card : ℝ) * (64 * k * (Real.log q)^2 / (q : ℝ)^2) := by
  have qpos : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have lpos : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have kpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hlog : Real.logb 2 k ≤ 2 * Real.log q := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    have h := Real.log_le_log kpos (by exact_mod_cast hkq : (k : ℝ) ≤ q)
    nlinarith [mul_nonneg lpos.le (show 0 ≤ Real.log 2 - 1 / 2 by linarith [Real.log_two_gt_d9])]
  change (q : ℝ)^3 / (32 * Real.log q) ≤ _ at hP
  calc
    _ ≤ q * (k : ℝ) * (2 * Real.log q) := by
      rw [show 2 * (((q - 1 : ℕ) : ℝ) * (k : ℝ) / 2 * Real.logb 2 k) =
        ((q - 1 : ℕ) : ℝ) * (k : ℝ) * Real.logb 2 k by ring]
      have hnon : 0 ≤ Real.logb 2 (k : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ k by omega))
      gcongr
      exact Nat.sub_le q 1
    _ = ((q : ℝ)^3 / (32 * Real.log q)) * (64 * k * (Real.log q)^2 / (q : ℝ)^2) := by
      field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hP (by positivity)

/-- Double-counting and Markov's inequality for any finite set of admissible primes.
The estimate holds simultaneously for every choice of primitive root at a good prime. -/
private theorem minor_success_for_primes {q k : ℕ} (hq : q.Prime)
    (hk : 0 < k) (hkq : k ≤ q) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ q ∣ p - 1)
    (E : ℝ) (hE : 0 ≤ E)
    (hbound : 2 * (((q - 1 : ℕ) : ℝ) * (k : ℝ) / 2 * Real.logb 2 k) ≤ P.card * E) :
    ∃ G ⊆ P, P.card ≤ 2 * G.card ∧
      ∀ p ∈ G, ∀ γ : ZMod p, IsPrimitiveRoot γ q →
        1 - E ≤ minorSuccess (q := q) (k := k) γ := by
  classical
  let A : Finset (MinorIndex q k) := univ
  let bad (p : ℕ) (a : MinorIndex q k) := ∃ γ : ZMod p, IsPrimitiveRoot γ q ∧ minorDet a γ = 0
  let B := ((q - 1 : ℕ) : ℝ) * (k : ℝ) / 2 * Real.logb 2 k
  have hSingle (a) (_ha : a ∈ A) : ((P.filter fun p => bad p a).card : ℝ) ≤ B := by
    obtain ⟨S, hSc, hS⟩ := bad_primes_for_one_minor hq hk a
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hSc
    intro p hp
    obtain ⟨hp', hb⟩ := mem_filter.mp hp
    have H := hP p hp'
    exact hS p H.1 H.2 hb
  have hsum := sum_card_filter_le P A bad B hSingle
  have hTotal : 2 * ∑ p ∈ P, ((A.filter (bad p)).card : ℝ) ≤ P.card * (A.card * E) := by
    calc
      _ ≤ 2 * (A.card * B) := by linarith
      _ = A.card * (2 * B) := by ring
      _ ≤ A.card * (P.card * E) := mul_le_mul_of_nonneg_left hbound
        (Nat.cast_nonneg _)
      _ = _ := by ring
  let G := P.filter fun p => ((A.filter (bad p)).card : ℝ) ≤ A.card * E
  refine ⟨G, filter_subset _ _, half_le_card_filter_of_sum P _ _ (by intros; positivity)
    (mul_nonneg (Nat.cast_nonneg _) hE) hTotal, ?_⟩
  obtain ⟨T, _, hT⟩ := exists_subset_card_eq (s := (univ : Finset (Fin q))) (by simpa using hkq)
  have ha : A.Nonempty := ⟨(⟨T, hT⟩, ⟨T, hT⟩), mem_univ _⟩
  have hc : 0 < (A.card : ℝ) := Nat.cast_pos.mpr ha.card_pos
  intro p hp γ hγ
  have hg := (mem_filter.mp hp).2
  let singular (a : MinorIndex q k) := minorDet a γ = 0
  have hle : (A.filter singular).card ≤ (A.filter (bad p)).card :=
    card_le_card (by
      intro a ha
      obtain ⟨hA, hs⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hA, γ, hγ, hs⟩)
  have hadd := A.card_filter_add_card_filter_not singular
  change 1 - E ≤ ((A.filter fun a => ¬ singular a).card : ℝ) / A.card
  apply (le_div_iff₀ hc).mpr
  have hadd' : ((A.filter singular).card : ℝ) + (A.filter fun a => ¬ singular a).card = A.card := by
    exact_mod_cast hadd
  have hle' : ((A.filter singular).card : ℝ) ≤ (A.filter (bad p)).card := by exact_mod_cast hle
  change ((A.filter (bad p)).card : ℝ) ≤ A.card * E at hg
  nlinarith

/-- Averaging over submatrices (Lemma `lem:average-minors`). The finite set can in
particular be all primes congruent to 1 modulo q up to any real cutoff. -/
theorem averaging_over_submatrices {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hkq : k ≤ q)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ q ∣ p - 1) (hne : P.Nonempty) :
    ∃ G ⊆ P, P.card ≤ 2 * G.card ∧
      ∀ p ∈ G, ∀ γ : ZMod p, IsPrimitiveRoot γ q →
        1 - minorSuccess (q := q) (k := k) γ ≤
          (((q - 1 : ℕ) : ℝ) * k * Real.logb 2 k) / P.card := by
  have hc : (0 : ℝ) < P.card := Nat.cast_pos.mpr hne.card_pos
  have hlog : 0 ≤ Real.logb 2 (k : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hk)
  obtain ⟨G, hGP, hhalf, hG⟩ := minor_success_for_primes hq hk hkq P hP
    ((((q - 1 : ℕ) : ℝ) * k * Real.logb 2 k) / P.card) (by positivity)
    (by field_simp; linarith)
  exact ⟨G, hGP, hhalf, fun p hp γ hγ => by linarith [hG p hp γ hγ]⟩

/-- The conclusion of the appendix at every prime satisfying the prime-count estimate. -/
theorem approximate_hyperinvertibility_at {q : ℕ} (hq : q.Prime) (hP : ManyPrimes q)
    (k : ℕ) (hk : 0 < k) (hkq : k ≤ q) :
    ∃ G ⊆ admissiblePrimes q, (admissiblePrimes q).card ≤ 2 * G.card ∧
      ∀ p ∈ G, ∀ γ : ZMod p, IsPrimitiveRoot γ q →
        1 - 64 * k * (Real.log q)^2 / (q : ℝ)^2 ≤ minorSuccess (q := q) (k := k) γ := by
  exact minor_success_for_primes hq hk hkq _ (fun _ hp => (mem_filter.mp hp).2)
    _ (by positivity) (minor_error_bound hq hk hkq hP)

/-- Appendix A follows from the infinitude of moduli satisfying the prime-count estimate. -/
theorem approximate_hyperinvertibility_of_many_primes
    (hP : {q : ℕ | q.Prime ∧ ManyPrimes q}.Infinite) :
    {q : ℕ | q.Prime ∧ ∀ k : ℕ, 0 < k → k ≤ q →
      ∃ G ⊆ admissiblePrimes q, (admissiblePrimes q).card ≤ 2 * G.card ∧
        ∀ p ∈ G, ∀ γ : ZMod p, IsPrimitiveRoot γ q →
          1 - 64 * k * (Real.log q)^2 / (q : ℝ)^2 ≤ minorSuccess (q := q) (k := k) γ}.Infinite := by
  apply hP.mono
  rintro q ⟨hq, hqP⟩
  exact ⟨hq, approximate_hyperinvertibility_at hq hqP⟩

end
end NTT
