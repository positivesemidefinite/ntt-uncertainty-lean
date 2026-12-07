import PrimeGap176.Upstream.SiegelWalfiszSmallConductor
import PrimeGap176.Upstream.VaughanLargeConductors

/-! The centered Bombieri–Vinogradov estimate, uniformly in the modulus cutoff. -/
namespace PrimeGap186
open Filter
open scoped BigOperators

theorem all_cutoff_centered_BV (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ (N : ℕ) in atTop, ∀ Q : ℕ,
      (Q : ℝ) ≤ Real.sqrt N / (Real.log N)^(j+5) →
      (∑ q ∈ Finset.Icc 1 Q, maxCenteredProgressionDiscrepancyUpTo N q) ≤
        D * N / (Real.log N)^j :=
  centered_bv_of_conductor_estimates
    ⟨exists_siegelWalfisz_smallConductorCenteredMass_le, largeConductorCenteredMass_le_abelEnvelope⟩ j

end PrimeGap186
