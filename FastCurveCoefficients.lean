import UniqueSplitTraceCoordinate
import GaussianHeckeIdentity
open private fastJacobiSym fastJacobiSym.eq from Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
namespace PowerfulEuclid.CoefficientGrowth

def quickSymbol (b n:ℕ):ℤ:=fastJacobiSym n b
theorem symbol_eq (b n:ℕ):jacobiSym (n:ℤ) b=quickSymbol b n:=congrFun (congrFun fastJacobiSym.eq _) _

def trialPair (p i:ℕ):ℤ×ℤ:=
  (if i%4=1 then (i:ℤ) else -(i:ℤ),Nat.sqrt (p-i*i))
def validPair (p:ℕ) (s:ℤ×ℤ):Bool:=decide ((p:ℤ)=s.1^2+s.2^2 ∧ s.1%4=1)
def quickTrace (p:ℕ):ℤ:=
  if p%4=3 then 0 else
    let s:=((List.range (Nat.sqrt p+1)).map (trialPair p)).find? (validPair p)
    let w:=s.getD (0,0)
    if p%4=1 ∧ validPair p w then 2*w.1 else arithmeticTrace p

theorem trace_eq_quick {p:ℕ} (hp:p.Prime):arithmeticTrace p=quickTrace p:=by
  let : Fact p.Prime:=⟨hp⟩
  unfold quickTrace
  split
  next inert=>
    have count:=trace_character p (show p≠2 by omega)
    rw [inert_character_sum p inert,add_zero] at count
    have E:arithmeticTrace p=(p:ℤ)+1-affineTraceCount p:=by simp [arithmeticTrace,hp,affineTraceCount]
    rw [E,count];ring
  next =>
    dsimp only
    split
    next h=>
      have F:=h.1
      obtain ⟨rep,sign⟩:=of_decide_eq_true h.2
      exact split_trace_from_squares (m:=p/4) (by omega) rep sign
    next=>rfl

def quickPower (p n:ℕ):ℤ:=if p=2 then if n=0 then 1 else 0 else
  (Nat.rec (motive:=fun _=>ℤ×ℤ) ((1:ℤ),quickTrace p) (fun _ v=>(v.2,quickTrace p*v.2-p*v.1)) n).1
def quickCoeff (n:ℕ):ℤ:=if n=0 then 0 else n.factorization.prod quickPower
theorem coeff_eq_quick (n:ℕ):(baseCurve ℚ).LFunction n=quickCoeff n:=by
  rw [arithmetic_correct]
  by_cases z:n=0
  · simp [arithmeticCoeff,quickCoeff,z]
  rw [arithmeticCoeff,quickCoeff,if_neg z,if_neg z]
  apply Finset.prod_congr rfl
  intro p hp
  have P:=Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hp)
  simp only [tracePower,quickPower,trace_eq_quick P]
#print axioms symbol_eq
#print axioms coeff_eq_quick
end PowerfulEuclid.CoefficientGrowth
