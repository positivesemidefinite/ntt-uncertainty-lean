import NTT.Soundness
import NTT.PITSubgroup

/-! The one-query test stated with its four uniform samples in the order of the manuscript. -/

namespace NTT.PIT
open Finset MvPolynomial
open scoped BigOperators

theorem avg_swap {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    (avg fun x => avg fun y => f x y) = (avg fun y => avg fun x => f x y) := by
  unfold avg
  rw [← sum_div, ← sum_div, sum_comm, div_div, div_div, mul_comm]

theorem avg_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    avg (fun x => f (e x)) = avg f := by
  simp only [avg, e.sum_comp, Fintype.card_congr e]

private theorem exists_sample_generator {q : ℕ} [Fact q.Prime] (p : PrimeSample q) :
    ∃ γ : ZMod p.val, IsPrimitiveRoot γ q := by
  exact exists_generator (mem_filter.mp p.prop).2.2

private noncomputable def generator (q : ℕ) [Fact q.Prime] (p : ℕ) : ZMod p := by
  classical
  exact if hp : p ∈ admissiblePrimes q then (exists_sample_generator (q := q) ⟨p,hp⟩).choose else 0

private theorem generator_spec (q : ℕ) [Fact q.Prime] (p : ℕ) (hp : p ∈ admissiblePrimes q) :
    IsPrimitiveRoot (generator q p) q := by
  simpa [generator, hp] using (exists_sample_generator (q := q) ⟨p,hp⟩).choose_spec

/-- All q-th roots of unity of the sampled prime field. -/
abbrev SubgroupSample (q p : ℕ) := {a : ZMod p // a^q = 1}

noncomputable def sampleEquiv {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {γ : ZMod p}
    (hγ : IsPrimitiveRoot γ q) : Fin q ≃ SubgroupSample q p := by
  let f (r : Fin q) : SubgroupSample q p :=
    ⟨γ^r.val, by rw [← pow_mul, Nat.mul_comm, pow_mul, hγ.pow_eq_one, one_pow]⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    exact Fin.ext (hγ.pow_inj i.isLt j.isLt (congrArg Subtype.val h))
  · intro a
    obtain ⟨i,hi,he⟩ := hγ.eq_pow_of_pow_eq_one a.prop
    exact ⟨⟨i,hi⟩, Subtype.ext he⟩

/-- A point is accepted on an undefined evaluation or when the sum in the prime field is zero. -/
def acceptsPoint {q n k : ℕ} [Fact q.Prime] (P : Input n k) (p : ℕ)
    (u : Fin n → ZMod p) (v : Fin n → ZMod q) (a : SubgroupSample q p) : Prop :=
  (∃ j, eval v (Input.red q (P.h j)) = 0) ∨
    ∑ j, eval u (Input.red p (P.f j)) * a.val^(P.exponent v j).val = 0

noncomputable def randomizedPrimeAcceptance {q n k : ℕ} [Fact q.Prime] (P : Input n k) : ℝ :=
  avg fun p : PrimeSample q => avg fun v : Fin n → ZMod q =>
    avg fun u : Fin n → ZMod p.val => avg fun a : SubgroupSample q p.val => ind (acceptsPoint P p.val u v a)

private lemma acceptance_eq {q n k : ℕ} [Fact q.Prime] (P : Input n k) :
    acceptance (q := q) P (generator q) = randomizedPrimeAcceptance (q := q) P := by
  classical
  unfold acceptance randomizedPrimeAcceptance
  rw [avg_swap]
  congr 1
  funext p
  congr 1
  funext v
  rw [avg_swap]
  congr 1
  funext u
  let e := sampleEquiv (p := p.val) (generator_spec q p.val p.prop)
  rw [← avg_equiv e (fun a => ind (acceptsPoint P p.val u v a))]
  congr 1
  funext r
  congr 1
  unfold Input.Accepts acceptsPoint
  congr 1
  apply propext
  change eval u (P.queryPoly v (generator q p.val) r) = 0 ↔
    ∑ j, eval u (Input.red p (P.f j)) * ((generator q p.val)^r.val)^(P.exponent v j).val = 0
  simp [Input.queryPoly, map_sum, pow_mul, mul_comm]

/-- Soundness and completeness of the one-query randomized-prime test. -/
theorem randomized_prime_test {q n k d w : ℕ} [Fact q.Prime]
    (P : Input n k) (hm : ManyPrimes q) (hc : P.Condensed)
    (hd : P.DegreeLE d) (hh : P.HeightLE w) (hw : 2 ≤ w) (hsize : 2*k*w < q) :
    (P.RealZero → randomizedPrimeAcceptance (q := q) P = 1) ∧
    (¬ P.RealZero → randomizedPrimeAcceptance (q := q) P ≤
      (k:ℝ)*d/q + 2*d*(k.choose 2)/q + d/((q:ℝ)+1) + 1/q +
        32*((q:ℝ)-1)*Real.log (k*w)/(q:ℝ)^4) := by
  rw [← acceptance_eq]
  exact ⟨one_query_completeness P hm hc (generator q),
    one_query_soundness P hm hc hd hh hw hsize (generator q) (generator_spec q)⟩

end NTT.PIT
