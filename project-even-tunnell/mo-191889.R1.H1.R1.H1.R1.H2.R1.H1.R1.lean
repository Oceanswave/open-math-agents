import OMAReductions.R_mo_191889_R1_H1_R1_H1_R1_H2_R1
/-! For eight of the thirteen semiprimes, congruences modulo eight and the smaller prime force both odd factors into the same squarefree part. The full descent eliminates these eight areas. The other five parameters remain in H1. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H1_R1_H1_R1_H2_R1_H1_R1
def H1 : Prop := ∀b∈([1649,3281,6001,6953,9673]:List ℕ),∀e f r s:ℕ,e*f=2*b → e≤f → 0<r → 0<s → 256<r*s → ¬IsSquare ((e*r^2+f*s^2)^2+4*(e*r^2)*(f*s^2))
def H2 : Prop := ∀b∈([697,1241,3961,3977,5321,7913,8249,8857]:List ℕ),∀u v:ℕ,0<u → u<v → u.Coprime v → ¬IsSquare (b*(2*u*v*(v-u)*(v+u)))

section Arithmetic
private def triangle (b:ℕ):Prop:=∃a d c:ℚ,0<a ∧ 0<d ∧ 0<c ∧ a^2+d^2=c^2 ∧ a*d=4*(b:ℚ)
private def quartic (u v:ℕ):ℕ:=2*u*v*(v-u)*(v+u)
private def represented (b:ℕ):Prop:=∃u v:ℕ,0<u ∧ u<v ∧ u.Coprime v ∧ IsSquare (b*quartic u v)

private theorem rational_parameter {b:ℕ} (pos:0<b):triangle b ↔
    ∃t:ℚ,0<t ∧ t<1 ∧ IsSquare (2*(b:ℚ)*t*(1-t^2)):=by
  have bp:0<(b:ℚ):=by exact_mod_cast pos
  constructor
  · rintro ⟨a,d,c,ap,dp,cp,right,area⟩
    have dc:d<c:=by nlinarith only [right,sq_pos_of_pos ap,dp,cp]
    have ac:0<a+c:=add_pos ap cp
    let t:=d/(a+c)
    refine ⟨t,div_pos dp ac,(div_lt_one ac).mpr (by linarith),a*d/(a+c),?_⟩
    have id:(a+c)^2-d^2=2*a*(a+c):=by nlinarith only [right]
    dsimp [t];field_simp [ac.ne']
    linear_combination (2*(b:ℚ))*id - a*(a+c)*area
  · rintro ⟨t,tp,one,w,sq⟩
    have room:0<1-t^2:=by nlinarith only [mul_pos (sub_pos.mpr one) (add_pos_of_pos_of_nonneg tp zero_le_one)]
    have wp:0<w*w:=by rw [←sq];positivity
    let h:ℚ:=2*b/|w|
    have hp:0<h:=div_pos (by positivity) (abs_pos.mpr (by rintro rfl;norm_num at wp))
    refine ⟨(1-t^2)*h,2*t*h,(1+t^2)*h,mul_pos room hp,by positivity,by positivity,by ring,?_⟩
    have nz:w≠0:=by rintro rfl;norm_num at wp
    have aw:|w|^2=w*w:=by rw [sq_abs,pow_two]
    dsimp [h];field_simp [abs_ne_zero.mpr nz]
    linear_combination 4*sq-4*aw

private theorem integral_parameter {b:ℕ} (pos:0<b):triangle b ↔ represented b:=by
  rw [rational_parameter pos]
  constructor
  · rintro ⟨t,tp,tu,w,eq⟩
    let u:=t.num.natAbs
    let v:=t.den
    have vp:0<v:=t.den_pos
    have qp:0<(v:ℚ):=by exact_mod_cast vp
    have un:(u:ℤ)=t.num:=Int.natAbs_of_nonneg (Rat.num_pos.mpr tp).le
    have frac:(u:ℚ)/v=t:=by
      have e:(u:ℚ)=(t.num:ℚ):=by exact_mod_cast un
      rw [e];exact t.num_div_den
    have u0:0<u:=by have q:= (div_pos_iff_of_pos_right qp).mp (frac.trans_gt tp);exact_mod_cast q
    have vv:u<v:=by have q:=(div_lt_one qp).mp (frac.trans_lt tu);exact_mod_cast q
    refine ⟨u,v,u0,vv,t.reduced,Rat.isSquare_natCast_iff.mp ⟨w*v^2,?_⟩⟩
    rw [←frac] at eq
    unfold quartic;push_cast [Nat.cast_sub vv.le]
    field_simp [qp.ne'] at eq
    linear_combination (v:ℚ)*eq
  · rintro ⟨u,v,up,lt,co,w,sq⟩
    have vp:0<(v:ℚ):=by exact_mod_cast up.trans lt
    refine ⟨(u:ℚ)/v,div_pos (by exact_mod_cast up) vp,(div_lt_one vp).mpr (by exact_mod_cast lt), (w:ℚ)/v^2,?_⟩
    have eq: (b:ℚ)*(2*u*v*((v:ℚ)-u)*(v+u))=w*w:=by
      unfold quartic at sq;simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub lt.le] using congrArg (fun n:ℕ=>(n:ℚ)) sq
    field_simp [vp.ne']
    linear_combination eq

private def outerValue (e f r s:ℕ):ℕ:=
  let A:=e*r^2
  let B:=f*s^2
  (A+B)^2+4*A*B

private theorem factors_give_triangle {b e f r s:ℕ} (bp:0<b) (ef:e*f=2*b)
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

private theorem partition:∀b∈([697,1241,1649,3281,3961,3977,5321,6001,6953,7913,8249,8857,9673]:List ℕ),b∈([1649,3281,6001,6953,9673]:List ℕ) ∨ b∈([697,1241,3961,3977,5321,7913,8249,8857]:List ℕ) ∧ 0<b:=by decide +kernel
end Arithmetic

theorem main:H1 → H2 → OMA.R_mo_191889_R1_H1_R1_H1_R1_H2_R1.H1:=by
  intro left solved b inside e f r s ef ordered rp sp high sq
  rcases partition b inside with rest|⟨covered,bp⟩
  · exact left b rest e f r s ef ordered rp sp high sq
  · have tri:=factors_give_triangle bp ef rp sp (show IsSquare (outerValue e f r s) from sq)
    obtain ⟨u,v,up,uv,co,hit⟩:=(integral_parameter bp).mp tri
    exact solved b covered u v up uv co hit
end OMA.R_mo_191889_R1_H1_R1_H1_R1_H2_R1_H1_R1
