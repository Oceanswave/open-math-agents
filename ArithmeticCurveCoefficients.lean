import EvenCurveCoefficients
namespace PowerfulEuclid.CoefficientGrowth
open WeierstrassCurve ArithmeticFunction Finset

def arithmeticTrace (p:ℕ):ℤ:=if hp:p.Prime then
  letI : Fact p.Prime:=⟨hp⟩
  (p:ℤ)-((Finset.univ:Finset (ZMod p×ZMod p)).filter (fun z=>z.2^2=z.1^3-4*z.1)).card
  else 0

def tracePower (p n:ℕ):ℤ:=if p=2 then if n=0 then 1 else 0 else
  (Nat.rec (motive:=fun _=>ℤ×ℤ) ((1:ℤ),arithmeticTrace p) (fun _ v=>(v.2,arithmeticTrace p*v.2-p*v.1)) n).1

def arithmeticCoeff (n:ℕ):ℤ:=if n=0 then 0 else n.factorization.prod tracePower

theorem pair_recurrence (a q:ℤ) (n:ℕ):
    Nat.rec ((1:ℤ),a) (fun _ v=>(v.2,a*v.2-q*v.1)) n=(recurrence a q n,recurrence a q (n+1)):=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [Nat.rec_add_one,ih];rfl

theorem powers_arithmetic (p:ℕ) (hp:p.Prime) (e:ℕ):
    (baseCurve ℚ).LFunction (p^e)=tracePower p e:=by
  by_cases two:p=2
  · subst p
    cases e with
    | zero=>simpa [tracePower] using (curve_multiplicative (baseCurve ℚ)).map_one
    | succ e=>simpa [tracePower] using (two_powers_zero (e+1) (by omega))
  letI : Fact p.Prime:=⟨hp⟩
  have T:arithmeticTrace p=(p:ℤ)+1-affineTraceCount p:=by simp [arithmeticTrace,hp,affineTraceCount]
  rw [tracePower,if_neg two,pair_recurrence,T]
  exact odd_prime_powers p hp two e

theorem arithmetic_correct (n:ℕ):(baseCurve ℚ).LFunction n=arithmeticCoeff n:=by
  by_cases zero:n=0
  · simp [arithmeticCoeff,zero]
  rw [arithmeticCoeff,if_neg zero,IsMultiplicative.multiplicative_factorization _ (curve_multiplicative _) zero]
  apply Finset.prod_congr rfl
  intro p mem
  exact powers_arithmetic p (Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using mem)) _

#print axioms powers_arithmetic
#print axioms arithmetic_correct
end PowerfulEuclid.CoefficientGrowth
