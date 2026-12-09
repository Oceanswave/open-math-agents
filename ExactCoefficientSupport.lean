import ExactSplitPrimeTrace
import Mathlib.Data.Nat.Choose.Dvd
namespace PowerfulEuclid.CoefficientGrowth
open ArithmeticFunction Finset

theorem split_power_residue {p m:ℕ} [Fact p.Prime] (form:p=4*m+1) (e:ℕ):
    ((baseCurve ℚ).LFunction (p^e):ZMod p)=((2*m).choose m:ZMod p)^e:=by
  have hp:p.Prime:=Fact.out
  have odd:p≠2:=by omega
  rw [powers_arithmetic p hp e,tracePower,if_neg odd,pair_recurrence]
  change (recurrence (arithmeticTrace p) p e:ZMod p)=_
  induction e using Nat.twoStepInduction with
  | zero=>simp [recurrence]
  | one=>simpa [recurrence] using split_trace_binomial form
  | more e a b=>
    simp only [recurrence,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,sub_zero]
    rw [split_trace_binomial form,b,pow_succ _ (e+1),mul_comm]

theorem split_power_nonzero {p:ℕ} (hp:p.Prime) (split:p%4=1) (e:ℕ):
    (baseCurve ℚ).LFunction (p^e)≠0:=by
  letI : Fact p.Prime:=⟨hp⟩
  let m:=p/4
  have form:p=4*m+1:=by dsimp [m];omega
  have cop:=hp.coprime_choose_of_lt (by omega : 2*m<p) (by omega : m≤2*m)
  have ne:((2*m).choose m:ZMod p)≠0:=by
    intro h
    exact (hp.coprime_iff_not_dvd.mp cop) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  intro h
  have eq:=split_power_residue form e
  rw [h,Int.cast_zero] at eq
  exact pow_ne_zero _ ne eq.symm

theorem curve_nonzero_iff (n:ℕ):
    (baseCurve ℚ).LFunction n≠0 ↔ Odd n ∧ ∃x y:ℕ,n=x^2+y^2:=by
  refine ⟨nonzero_odd_norm,?_⟩
  rintro ⟨odd,norm⟩
  have nz:n≠0:=by obtain ⟨k,E⟩:=odd;omega
  rw [IsMultiplicative.multiplicative_factorization _ (curve_multiplicative _) nz]
  apply Finset.prod_ne_zero_iff.mpr
  intro p H
  have mem:p∈n.primeFactors:=by simpa only [Nat.support_factorization] using H
  have hp:=Nat.prime_of_mem_primeFactors mem
  have diff:p≠2:=by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors mem))
  have residues:p%4=1 ∨ p%4=3:=by obtain ⟨k,E⟩:=hp.odd_of_ne_two diff;omega
  rcases residues with split|inert
  · exact split_power_nonzero hp split _
  · obtain ⟨k,E⟩:=Nat.eq_sq_add_sq_iff.mp norm p mem inert
    change (baseCurve ℚ).LFunction (p^(n.factorization p))≠0
    rw [Nat.factorization_def n hp,E,←two_mul,(inert_prime_coefficients p hp inert k).1]
    exact pow_ne_zero _ (neg_ne_zero.mpr (by exact_mod_cast hp.ne_zero))
#print axioms split_power_residue
#print axioms split_power_nonzero
#print axioms curve_nonzero_iff
end PowerfulEuclid.CoefficientGrowth
