import InertPrimeTwists
import Mathlib.NumberTheory.SumTwoSquares
namespace PowerfulEuclid.CoefficientGrowth
open ArithmeticFunction WeierstrassCurve Finset

theorem curve_coefficient_support {n:ℕ} (nonzero:(baseCurve ℚ).LFunction n≠0):
    ∃x y:ℕ,n=x^2+y^2:=by
  have nn:n≠0:=by intro e;simpa [e] using nonzero
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p mem inert
  let hp:=Nat.prime_of_mem_primeFactors mem
  have hs:p∈n.factorization.support:=by simpa only [Nat.support_factorization] using mem
  rw [←Nat.factorization_def n hp]
  by_contra odd
  obtain ⟨k,H⟩:=Nat.not_even_iff_odd.mp odd
  have value:=inert_prime_coefficients p hp inert k
  apply nonzero
  rw [IsMultiplicative.multiplicative_factorization _ (curve_multiplicative _) nn]
  apply Finset.prod_eq_zero hs
  rw [H];exact value.2

theorem twist_sum_supported (b N:ℕ):
    ∑n∈Finset.range N,(jacobiSym (n:ℤ) b:ℂ)*((baseCurve ℚ).LFunction n:ℂ)/n=
    ∑n∈(Finset.range N).filter (fun n=>∃x y:ℕ,n=x^2+y^2),
      (jacobiSym (n:ℤ) b:ℂ)*((baseCurve ℚ).LFunction n:ℂ)/n:=by
  classical
  apply Eq.symm
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro n mem no
  have van:(baseCurve ℚ).LFunction n=0:=by
    by_contra nz
    exact no (Finset.mem_filter.mpr ⟨mem,curve_coefficient_support nz⟩)
  simp [van]
#print axioms curve_coefficient_support
#print axioms twist_sum_supported
end PowerfulEuclid.CoefficientGrowth
