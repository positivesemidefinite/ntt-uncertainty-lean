import NTT.Basic
import NTT.PITSeparation

namespace NTT.PIT
open Finset MvPolynomial
open scoped BigOperators

abbrev PrimeSample (q : ℕ) := {p // p ∈ admissiblePrimes q}

instance {q : ℕ} (p : PrimeSample q) : Fact p.val.Prime :=
  ⟨(Finset.mem_filter.mp p.property).2.1⟩

lemma primeSample_ge {q : ℕ} (p : PrimeSample q) : q+1 ≤ p.val := by
  have hp := (Finset.mem_filter.mp p.property).2
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.1.one_lt) hp.2).trans_lt
    (Nat.sub_lt hp.1.pos Nat.one_pos)

lemma primeSample_nonempty {q : ℕ} (hq : q.Prime) (hm : ManyPrimes q) : Nonempty (PrimeSample q) := by
  have hq' : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have hl := Real.log_pos hq'
  have hu : 0 < (q:ℝ)^3/(32*Real.log q) := by positivity
  have ha := hu.trans_le hm
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (by exact_mod_cast ha : 0 < (admissiblePrimes q).card)
  exact ⟨⟨p,hp⟩⟩

/-- Acceptance probability with independent uniform v, p, r and u. Sampling r uniformly
enumerates the subgroup through the powers of the chosen primitive root. -/
noncomputable def acceptance {q n k : ℕ} [Fact q.Prime] (P : Input n k)
    (γ : (p : ℕ) → ZMod p) : ℝ :=
  avg fun v : Fin n → ZMod q =>
    avg fun p : PrimeSample q =>
      avg fun r : Fin q =>
        avg fun u : Fin n → ZMod p.val => ind (P.Accepts v (γ p.val) r u)

theorem completeness_of_coefficients_zero {q n k : ℕ} [hq : Fact q.Prime]
    (P : Input n k) (hm : ManyPrimes q) (γ : (p : ℕ) → ZMod p)
    (hf : ∀ j, P.f j = 0) : acceptance (q := q) P γ = 1 := by
  letI := primeSample_nonempty hq.out hm
  unfold acceptance
  simp only [ind_of_true (P.accepts_of_coefficients_zero hf ..), avg_const]

/-- Probability of the zero evaluations for a fixed integer vector. -/
noncomputable def zeroProb {q : ℕ} (γ : (p : ℕ) → ZMod p) (c : Fin q → ℤ) : ℝ :=
  avg fun p : PrimeSample q => avg fun r : Fin q =>
    ind (NTT.evalVec (γ p.val) (fun i => (c i : ZMod p.val)) r = 0)

noncomputable def fourierError (q : ℕ) (W : ℝ) : ℝ := 1 / q + 32*((q:ℝ)-1)*Real.log W/(q:ℝ)^4

lemma zeroProb_le_of_support {q : ℕ} [hq : Fact q.Prime] (hm : ManyPrimes q)
    (W : ℝ) (γ : (p : ℕ) → ZMod p) (c : Fin q → ℤ)
    (hs : (q:ℝ)-1-32*((q:ℝ)-1)*Real.log W/(q:ℝ)^3 ≤
      (∑ p ∈ admissiblePrimes q, ((NTT.support (NTT.evalVec (γ p) (fun i => (c i : ZMod p)))).card : ℝ)) /
        (admissiblePrimes q).card) : zeroProb γ c ≤ fourierError q W := by
  classical
  letI := primeSample_nonempty hq.out hm
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq.out.pos
  let s (p : ℕ) := NTT.support (NTT.evalVec (γ p) (fun i => (c i : ZMod p)))
  have hc (p : PrimeSample q) : avg (fun r : Fin q =>
      ind (NTT.evalVec (γ p.val) (fun i => (c i : ZMod p.val)) r = 0)) =
      (q - (s p.val).card : ℝ) / q := by
    rw [avg_ind, Fintype.card_fin]
    congr 1
    have hh := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin q)))
      (fun r => NTT.evalVec (γ p.val) (fun i => (c i : ZMod p.val)) r = 0)
    simp only [card_univ, Fintype.card_fin] at hh
    have hset : (univ.filter (fun r => ¬ NTT.evalVec (γ p.val) (fun i => (c i : ZMod p.val)) r = 0)) = s p.val := by
      ext r
      simp [s]
    rw [hset] at hh
    exact eq_sub_iff_add_eq.mpr (by exact_mod_cast hh)
  have he : zeroProb γ c =
      (q - (∑ p ∈ admissiblePrimes q, ((s p).card : ℝ)) / (admissiblePrimes q).card) / q := by
    unfold zeroProb
    simp_rw [hc]
    unfold avg
    rw [← sum_div, sum_sub_distrib]
    simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe]
    rw [Finset.sum_coe_sort (admissiblePrimes q) (fun p => ((s p).card : ℝ))]
    have hn : ((admissiblePrimes q).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr (by obtain ⟨p⟩ := ‹Nonempty (PrimeSample q)›; exact ⟨_,p.prop⟩))
    field_simp
  rw [he]
  apply (div_le_iff₀ hq').mpr
  change _ ≤ (1 / (q:ℝ) + 32*((q:ℝ)-1)*Real.log W/(q:ℝ)^4) * q
  have hcalc : (1 / (q:ℝ) + 32*((q:ℝ)-1)*Real.log W/(q:ℝ)^4) * q =
      1 + 32*((q:ℝ)-1)*Real.log W/(q:ℝ)^3 := by field_simp
  rw [hcalc]
  change (q:ℝ)-1-32*((q:ℝ)-1)*Real.log W/(q:ℝ)^3 ≤ _ at hs
  change (q:ℝ) - (∑ p ∈ admissiblePrimes q, ((s p).card : ℝ)) / _ ≤ _
  change _ ≤ (∑ p ∈ admissiblePrimes q, ((s p).card : ℝ)) / _ at hs
  linarith

end NTT.PIT
