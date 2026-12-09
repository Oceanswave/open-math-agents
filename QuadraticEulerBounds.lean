import EllipticCoefficientGrowth
namespace PowerfulEuclid.CoefficientGrowth
open PowerSeries

def recurrence (a b:ℤ):ℕ→ℤ
  | 0=>1
  | 1=>a
  | k+2=>a*recurrence a b (k+1)-b*recurrence a b k

noncomputable def quad (a b:ℤ):PowerSeries ℤ:=1-C a*X+C b*X^2

theorem quad_reciprocal (a b:ℤ):
    PowerSeries.invOfUnit (quad a b) 1=PowerSeries.mk (recurrence a b):=by
  let F:=PowerSeries.mk (recurrence a b)
  have prod:quad a b*F=1:=by
    have alg:quad a b*F=F-C a*(F*X^1)+C b*(F*X^2):=by unfold quad;ring
    rw [alg]
    ext n
    simp only [map_add,map_sub,coeff_C_mul,coeff_mul_X_pow',F,coeff_mk,coeff_one]
    match n with
    | 0=>simp [recurrence]
    | 1=>simp [recurrence]
    | k+2=>simp [recurrence]
  have one:constantCoeff (quad a b)=1:=by simp [quad]
  have inv:=PowerSeries.mul_invOfUnit (quad a b) 1 one
  change _=F
  calc
    _ = (quad a b*F)*PowerSeries.invOfUnit (quad a b) 1:=by rw [prod,one_mul]
    _ = F*(quad a b*PowerSeries.invOfUnit (quad a b) 1):=by ring
    _ = F:=by rw [inv,mul_one]

theorem recurrence_bound {q a b:ℤ} (Q:2≤q) (A:|a|≤q^2) (B:|b|≤q) (n:ℕ):
    |recurrence a b n|≤(q^3)^n:=by
  have P:1≤q^3:=by nlinarith [sq_nonneg (q-2),mul_nonneg (by linarith : 0≤q-2) (sq_nonneg q)]
  have gain:q^2+q≤q^3:=by nlinarith [mul_nonneg (by linarith : 0≤q-2) (sq_nonneg q),sq_nonneg (q-1)]
  induction n using Nat.twoStepInduction with
  | zero=>simp [recurrence]
  | one=>simp only [recurrence,pow_one];linarith only [A,gain,Q]
  | more n h₀ h₁=>
    have inc:(q^3)^n≤(q^3)^(n+1):=pow_le_pow_right₀ P (by omega)
    calc
      |recurrence a b (n+2)| ≤ |a*recurrence a b (n+1)|+|b*recurrence a b n|:=abs_sub _ _
      _ ≤ q^2*(q^3)^(n+1)+q*(q^3)^(n+1):=by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul A h₁ (abs_nonneg _) (sq_nonneg _)) (mul_le_mul B (h₀.trans inc) (abs_nonneg _) (by omega))
      _ = (q^2+q)*(q^3)^(n+1):=by ring
      _ ≤ q^3*(q^3)^(n+1):=mul_le_mul_of_nonneg_right gain (pow_nonneg (by omega) _)
      _ = (q^3)^(n+2):=by ring

theorem quad_coeff_bound {q a b:ℤ} (Q:2≤q) (A:|a|≤q^2) (B:|b|≤q) (n:ℕ):
    |coeff n (PowerSeries.invOfUnit (quad a b) 1)|≤(q^n)^3:=by
  rw [quad_reciprocal,coeff_mk,←pow_mul, mul_comm n 3,pow_mul]
  exact recurrence_bound Q A B n
#print axioms quad_reciprocal
#print axioms recurrence_bound
#print axioms quad_coeff_bound
end PowerfulEuclid.CoefficientGrowth

