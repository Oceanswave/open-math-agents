import DyadicOrbitAlternative
import Mathlib.Data.ZMod.Basic
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def residualFromDenominators (n q d:ℕ):ℕ:=((2:ZMod q)^n*(d:ZMod q)⁻¹).val

theorem residual_modular {b h:ℕ} (win:inner b h) (s:Bool):
    (residual b h s:ZMod (qden b h))=(2:ZMod (qden b h))^level b*(dden b h s:ZMod (qden b h))⁻¹:=by
  let n:=level b
  let j:=anchor h
  let q:=qden b h
  let p:ℕ:=(vertex n j).1
  have qz:((vertex n j).2:ZMod q)=0:=ZMod.natCast_self q
  have fit:j<2^n:=inner_fit win
  have dr:(fanResidual n (2*h):ZMod q)= -(2:ZMod q)^n*p:=by
    simp only [fanResidual,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat]
    change (j:ZMod q)*q-(2:ZMod q)^n*p=_
    simp
  change (residual b h s:ZMod q)=(2:ZMod q)^n*(dden b h s:ZMod q)⁻¹
  cases s
  · have old:=oriented n (2*h) (by dsimp [j,anchor] at fit;omega)
    have det:=congrArg (fun v:ℕ=>(v:ZMod q)) old
    push_cast at det
    change ((vertex n (2*h)).2:ZMod q)*p=((vertex n (2*h)).1:ZMod q)*(vertex n j).2+1 at det
    rw [qz,mul_zero,zero_add] at det
    have inv:(dden b h false:ZMod q)⁻¹=(p:ZMod q):=ZMod.inv_eq_of_mul_eq_one _ _ _ det
    change ((-(fanResidual n (2*h)):ℤ):ZMod q)=_
    rw [Int.cast_neg,inv,dr];ring
  · have old:=oriented n j fit
    have det:=congrArg (fun v:ℕ=>(v:ZMod q)) old
    push_cast at det
    change ((vertex n j).2:ZMod q)*(vertex n (j+1)).1=(p:ZMod q)*(vertex n (j+1)).2+1 at det
    rw [qz,zero_mul] at det
    have inv:(dden b h true:ZMod q)⁻¹= -(p:ZMod q):=by
      apply ZMod.inv_eq_of_mul_eq_one
      change ((vertex n (j+1)).2:ZMod q)*(-p)=1
      linear_combination det
    change (fanResidual n (2*h):ZMod q)=_
    rw [inv,dr];ring

theorem residual_integer_box {b h:ℕ} {s:Bool} (box:ParameterBox (θ b h s) (z b h s) (mass b h)):
    39*(qden b h:ℤ)<400*residual b h s ∧ 400*residual b h s<41*(qden b h:ℤ):=by
  let q:ℝ:=qden b h
  let N:ℝ:=(2:ℝ)^level b
  have Q:0<q:=by dsimp [q,qden,den];exact_mod_cast positive _ _
  have P:0<N:=by dsimp [N];positivity
  have A: (residual b h s:ℝ)*q=N*z b h s:=residual_identity b h s
  have B: N*mass b h=q^2:=by dsimp [mass,q,N];field_simp
  have L:=mul_lt_mul_of_pos_left box.ratioLow P
  have H:=mul_lt_mul_of_pos_left box.ratioHigh P
  have l:39*q<400*(residual b h s:ℝ):=by
    apply (mul_lt_mul_iff_left₀ Q).mp
    nlinarith only [L,A,B]
  have u:400*(residual b h s:ℝ)<41*q:=by
    apply (mul_lt_mul_iff_left₀ Q).mp
    nlinarith only [H,A,B]
  dsimp only [q] at l u
  exact ⟨by exact_mod_cast l,by exact_mod_cast u⟩

theorem denominator_test {b h:ℕ} (win:inner b h) (s:Bool)
    (box:ParameterBox (θ b h s) (z b h s) (mass b h)):
    let q:=qden b h
    let D:=residualFromDenominators (level b) q (dden b h s)
    residual b h s=(D:ℤ) ∧ 39*q<400*D ∧ 400*D<41*q:=by
  let q:=qden b h
  have qp:0<q:=positive _ _
  letI : NeZero q:=⟨qp.ne'⟩
  let D:=residual b h s
  obtain ⟨l,u⟩:=residual_integer_box box
  change 39*(q:ℤ)<400*D at l
  change 400*D<41*(q:ℤ) at u
  have dp:0≤D:=by omega
  have lim:D.toNat<q:=by omega
  have cast:(D.toNat:ZMod q)=(D:ZMod q):=by rw [←Int.cast_natCast,Int.toNat_of_nonneg dp]
  have C:=congrArg ZMod.val (cast.trans (residual_modular win s))
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt lim] at C
  change D.toNat=residualFromDenominators (level b) q (dden b h s) at C
  change D=_ ∧ _ ∧ _
  rw [←C]
  exact ⟨by omega,by omega,by omega⟩
#print axioms residual_modular
#print axioms residual_integer_box
#print axioms denominator_test
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
