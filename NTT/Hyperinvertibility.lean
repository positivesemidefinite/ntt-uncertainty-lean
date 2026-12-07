import NTT.Admissible
import NTT.Minors

namespace NTT

/-- Approximate Hyperinvertibility. For infinitely many prime orders and each
minor size, half of the admissible characteristics have the stated success
probability, simultaneously for all choices of the primitive root. -/
theorem approximate_hyperinvertibility :
    {q : ℕ | q.Prime ∧ ∀ k : ℕ, 0 < k → k ≤ q →
      ∃ G ⊆ admissiblePrimes q, (admissiblePrimes q).card ≤ 2 * G.card ∧
        ∀ p ∈ G, ∀ γ : ZMod p, IsPrimitiveRoot γ q →
          1 - 64 * k * (Real.log q)^2 / (q : ℝ)^2 ≤ minorSuccess (q := q) (k := k) γ}.Infinite :=
  approximate_hyperinvertibility_of_many_primes infinite_many_primes

end NTT
