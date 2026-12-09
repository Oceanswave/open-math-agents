import SquareAbscissaDoubling
namespace PowerfulEuclid.CongruentCurve
open Set WeierstrassCurve

def twistCurve (N:ℚ):WeierstrassCurve ℚ:=⟨0,0,0,-N^2,0⟩
abbrev CurvePoint (N:ℚ):Type:=(twistCurve N).toAffine.Point
def abscissa {N:ℚ}:CurvePoint N→ℚ
  | .zero=>0
  | .some x _ _=>x

theorem curve_discriminant (N:ℚ):(twistCurve N).Δ=64*N^6:=by
  simp [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈,twistCurve]
  <;> ring

theorem point_equation (N x y:ℚ):(twistCurve N).toAffine.Equation x y ↔ y^2=x*(x^2-N^2):=by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [twistCurve,zero_mul,zero_add,add_zero,neg_mul]
  constructor <;> intro h <;> linear_combination h

theorem point_regular {N x y:ℚ} (Np:0<N):
    (twistCurve N).toAffine.Nonsingular x y ↔ y^2=x*(x^2-N^2):=by
  rw [←WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero,point_equation]
  rw [curve_discriminant];positivity

def doubledX (N x y:ℚ):ℚ:=((x^2+N^2)/(2*y))^2

theorem group_double_x {N x y:ℚ} (Np:0<N) (reg:(twistCurve N).toAffine.Nonsingular x y) (nz:y≠0):
    abscissa ((WeierstrassCurve.Affine.Point.some x y reg:CurvePoint N)+.some x y reg)=doubledX N x y:=by
  have neg:(twistCurve N).toAffine.negY x y= -y:=by simp [WeierstrassCurve.Affine.negY,twistCurve]
  have dne:y≠(twistCurve N).toAffine.negY x y:=by rw [neg];exact fun h=>nz (by linarith)
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne dne]
  change (twistCurve N).toAffine.addX x x ((twistCurve N).toAffine.slope x x y y)=_
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl dne,neg]
  simp only [WeierstrassCurve.Affine.addX,twistCurve,zero_mul,add_zero,sub_zero,zero_add,sub_neg_eq_add]
  unfold doubledX
  have eq:=(point_regular Np).mp reg
  rw [←two_mul y]
  field_simp
  linear_combination -8*x*eq

theorem double_positive {N x y:ℚ} (Np:0<N) (nz:y≠0):0<doubledX N x y:=by
  apply sq_pos_of_ne_zero
  exact div_ne_zero (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos Np))) (mul_ne_zero (by norm_num) nz)

theorem double_valuation {N x y:ℚ} (Np:0<N) (nz:y≠0) (eq:y^2=x*(x^2-N^2))
    (different:padicValRat 2 x≠padicValRat 2 N):
    padicValRat 2 (doubledX N x y)=min (2*padicValRat 2 x) (2*padicValRat 2 N)-padicValRat 2 x-2:=by
  have nzprod:x*(x^2-N^2)≠0:=eq ▸ pow_ne_zero 2 nz
  obtain ⟨xn,dn⟩:=mul_ne_zero_iff.mp nzprod
  have plus:0<x^2+N^2:=add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos Np)
  have vdiff:padicValRat 2 (x^2)≠padicValRat 2 (N^2):=by rw [padicValRat.pow,padicValRat.pow];norm_num;omega
  have vp:=padicValRat.add_eq_min plus.ne' (pow_ne_zero 2 xn) (pow_ne_zero 2 Np.ne') vdiff
  have vm:=padicValRat.add_eq_min (p:=2) (q:=x^2) (r:=-(N^2)) (by simpa [sub_eq_add_neg] using dn)
    (pow_ne_zero 2 xn) (neg_ne_zero.mpr (pow_ne_zero 2 Np.ne')) (by rwa [padicValRat.neg])
  rw [←sub_eq_add_neg,padicValRat.neg] at vm
  have factor:=congrArg (padicValRat 2) eq
  rw [padicValRat.pow,padicValRat.mul xn dn,vm] at factor
  have two:padicValRat 2 (2:ℚ)=1:=padicValRat.self (by decide : 1<2)
  rw [doubledX,padicValRat.pow,padicValRat.div plus.ne' (mul_ne_zero (by norm_num) nz),
    padicValRat.mul (by norm_num : (2:ℚ)≠0) nz,two,vp]
  simp only [padicValRat.pow,Nat.cast_ofNat] at factor ⊢
  omega
#print axioms point_regular
#print axioms group_double_x
#print axioms double_valuation
end PowerfulEuclid.CongruentCurve
