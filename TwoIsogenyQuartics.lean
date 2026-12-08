import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter

theorem factors_give_triangle {b e f r s:ℕ} (bp:0<b) (ef:e*f=2*b)
    (rp:0<r) (sp:0<s) (sq:IsSquare (outerValue e f r s)):triangle b:=by
  obtain ⟨w,hw⟩:=sq
  let A:ℚ:=e*r^2
  let B:ℚ:=f*s^2
  let X:ℚ:=2*(r:ℚ)*s
  have xq:0<X:=by dsimp[X];positivity
  have product:(e:ℚ)*f=2*b:=by exact_mod_cast ef
  have val:(A+B)^2+4*A*B=(w:ℚ)^2:=by
    dsimp[A,B]
    unfold outerValue at hw
    exact_mod_cast (by simpa only [pow_two] using hw : (e*r^2+f*s^2)^2+4*(e*r^2)*(f*s^2)=w^2)
  have common:4*A*B=2*b*X^2:=by
    dsimp[A,B,X];linear_combination (4*(r:ℚ)^2*s^2)*product
  have nonzero:0<(2:ℚ)*b*X^2:=by
    have bq:0<(b:ℚ):=by exact_mod_cast bp
    positivity
  have aq:0≤A:=by dsimp[A];positivity
  have bq:0≤B:=by dsimp[B];positivity
  have yp:0<A+B:=by nlinarith only [nonzero,common,aq,bq,sq_nonneg (A-B)]
  have wp:0≤(w:ℚ):=by positivity
  have gap:(A-B)^2<(w:ℚ)^2:=by nlinarith only [val,common,nonzero]
  have le1:A-B<w:=by nlinarith only [gap,wp,sq_nonneg ((w:ℚ)-(A-B))]
  have le2:-(A-B)<w:=by nlinarith only [gap,wp,sq_nonneg ((w:ℚ)+(A-B))]
  refine ⟨((w:ℚ)-(A-B))/X,((w:ℚ)+(A-B))/X,2*(A+B)/X,div_pos (sub_pos.mpr le1) xq,
    div_pos (by linarith only [le2]) xq,by positivity,?_,?_⟩
  · field_simp [xq.ne'];nlinarith only [val]
  · field_simp [xq.ne'];nlinarith only [val,common]

def smallFactorCover (b:ℕ):Prop:=∃e f r s:ℕ,e*f=2*b ∧ e≤f ∧ 0<r ∧ 0<s ∧ IsSquare (outerValue e f r s)

theorem ordered_factors {b e f r s:ℕ} (ef:e*f=2*b) (rp:0<r) (sp:0<s)
    (sq:IsSquare (outerValue e f r s)):∃i j u v:ℕ,i*j=2*b ∧ i≤j ∧ 0<u ∧ 0<v ∧
        u*v=r*s ∧ IsSquare (outerValue i j u v):=by
  rcases le_total e f with h|h
  · exact ⟨e,f,r,s,ef,h,rp,sp,rfl,sq⟩
  · refine ⟨f,e,s,r,by rwa [mul_comm],h,sp,rp,mul_comm _ _,?_⟩
    convert sq using 1
    unfold outerValue;ring

theorem small_factor_equivalence {b:ℕ} (bp:0<b) (sf:Squarefree (2*b)) (odd:b%2=1):
    represented b ↔ smallFactorCover b:=by
  constructor
  · intro rep
    obtain ⟨x,y,z,w,xp,zp,co,lo,hi⟩:=(triangle_progression bp).mp ((integral_parameter bp).mpr rep)
    obtain ⟨e,f,r,s,ef,X,rp,sp,W⟩:=progression_factors bp sf odd xp zp co lo hi
    have sq:IsSquare (outerValue e f r s):=⟨w,by simpa only [outerValue,pow_two] using W.symm⟩
    obtain ⟨i,j,u,v,ij,h,up,vp,_,eq⟩:=ordered_factors ef rp sp sq
    exact ⟨i,j,u,v,ij,h,up,vp,eq⟩
  · rintro ⟨e,f,r,s,ef,_,rp,sp,sq⟩
    exact (integral_parameter bp).mp (factors_give_triangle bp ef rp sp sq)

#print axioms factors_give_triangle
#print axioms small_factor_equivalence
end PowerfulEuclid.CongruentFilter
