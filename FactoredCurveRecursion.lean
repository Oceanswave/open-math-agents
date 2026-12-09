import FastCurveCoefficients
import DistributionAtCusps
namespace PowerfulEuclid.CoefficientGrowth
open GaussianShells

def factorCoeff : ℕ→ℕ→ℤ
  | 0,n=>quickCoeff n
  | h+1,n=>if n≤1 then (n:ℤ) else if 2∣n then 0 else
    let p:=n.minFac
    let m:=n/p
    quickTrace p*factorCoeff h m - (if p∣m then (p:ℤ)*factorCoeff h (m/p) else 0)

theorem factorCoeff_correct (h n:ℕ):factorCoeff h n=(baseCurve ℚ).LFunction n:=by
  induction h generalizing n with
  | zero=>exact (coeff_eq_quick n).symm
  | succ h ih=>
    rw [factorCoeff]
    split
    next small=>
      interval_cases n <;> simp [(curve_multiplicative (baseCurve ℚ)).map_one]
    next large=>
      split
      next even=>exact (even_coefficients_zero even).symm
      next odd=>
        let p:=n.minFac
        let m:=n/p
        have hp:p.Prime:=Nat.minFac_prime (by omega)
        have dvd:p∣n:=Nat.minFac_dvd n
        have id:p*m=n:=Nat.mul_div_cancel' dvd
        have nt:p≠2:=by intro e;exact odd (e ▸ dvd)
        have Q:=curve_hecke_coeff hp nt m
        change quickTrace p*factorCoeff h m-(if p∣m then (p:ℤ)*factorCoeff h (m/p) else 0)=_
        rw [ih,ih,←trace_eq_quick hp,←id]
        by_cases d:p∣m <;> simp only [d,if_true,if_false] at Q ⊢ <;> exact_mod_cast Q.symm
#print axioms factorCoeff_correct
end PowerfulEuclid.CoefficientGrowth
