import FrickeHornerCertificate
import FactoredCurveRecursion
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open PowerfulEuclid.HornerBounds

def fastNumer (b n:ℕ):ℤ:=if 2∣n then 0 else
  let a:=factorCoeff 20 n
  if a=0 then 0 else 2*quickSymbol b n*a

theorem fastNumer_eq (b:ℕ):numer b=fastNumer b:=by
  funext n
  rw [numer,fastNumer,←coeff_eq_quick,factorCoeff_correct]
  split
  next even=>simp [even_coefficients_zero even]
  next=>dsimp only;split <;> simp_all

def block (c:ℕ→ℤ) (S lo hi:ℤ) (j:ℕ) (z:ℤ):ℕ→ℤ
  | 0=>z
  | h+1=>
    let t:=block c S lo hi (j+1) z h
    (c j*S)/(max 1 (j:ℤ)) + (t*(if 0≤t then lo else hi))/S
termination_by structural h=>h

theorem block_join (c:ℕ→ℤ) (S lo hi:ℤ) (j h m:ℕ):
    horner c S lo hi j (h+m)=block c S lo hi j (horner c S lo hi (j+h) m) h:=by
  induction h generalizing j with
  | zero=>simp [block]
  | succ h ih=>
    rw [Nat.succ_add,horner,block,ih,show j+1+h=j+(h+1) by omega]

theorem append_certificate {c:ℕ→ℤ} {S lo hi a z:ℤ} {j h m:ℕ}
    (later:horner c S lo hi (j+h) m=z) (this_:block c S lo hi j z h=a):horner c S lo hi j (h+m)=a:=by
  rw [block_join,later,this_]
#print axioms fastNumer_eq
#print axioms append_certificate
end PowerfulEuclid.CoefficientGrowth.GaussianShells
