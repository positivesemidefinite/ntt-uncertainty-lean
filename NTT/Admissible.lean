import NTT.AdmissibleAveraging
import NTT.PrimeInterval
import NTT.GoodModulus
import PrimeGap176.Upstream.OrdinaryDistribution

/-! Infinitude of prime orders satisfying the quantitative admissibility condition. -/

namespace NTT

/-- The manuscript's Admissible Primes lemma, using the centered
Bombieri--Vinogradov theorem for all cutoffs. -/
theorem infinite_many_primes : {q : ℕ | q.Prime ∧ ManyPrimes q}.Infinite := by
  apply infinite_manyPrimes_of_average PrimeGap186.maxCenteredProgressionDiscrepancyUpTo
    PrimeGap186.maxCenteredProgressionDiscrepancyUpTo_nonneg _ eventually_many_primes_interval
    eventually_manyPrimes_of_small_discrepancy
  exact PrimeGap186.all_cutoff_centered_BV 2

end NTT
