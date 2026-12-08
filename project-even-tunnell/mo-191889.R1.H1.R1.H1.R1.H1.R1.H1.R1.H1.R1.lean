import OMAReductions.R_mo_191889_R1_H1_R1_H1_R1_H1_R1_H1_R1
/-! Qin proved that if a prime p is 1 modulo 16 and the class numbers of discriminants -4p and -8p differ modulo 16, then 2p is noncongruent (Math. Ann. 383, 1647–1686). H2 isolates this arithmetic theorem in reduced-form notation. H3 checks the finite class-number inequalities. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
def H1 : Prop := ∀b∈([1601,3889,4049,4801,5153,5233,5441,5569,5857,6337,6529,7121,7841,8209,8353,8369,8513,8609,8641,9137,9473,9521,9601]:List ℕ),∀e f r s:ℕ,e*f=2*b → e≤f → 0<r → 0<s → 256<r*s → ¬IsSquare ((e*r^2+f*s^2)^2+4*(e*r^2)*(f*s^2))
def H2 : Prop := let C:=fun m:ℕ=>((List.range (Nat.sqrt (4*m/3)+1)).flatMap fun a=>
    (List.range (a/2+1)).flatMap fun k=>let s:=m+k^2;let c:=s/a
      if 0<a ∧ s%a=0 ∧ a≤c ∧ a.Coprime ((2*k).gcd c) then
        (if 0<k ∧ 2*k<a ∧ a<c then [(a,k,false),(a,k,true)] else [(a,k,false)])
      else []).toFinset.card
  ∀p:ℕ,p.Prime → p%16=1 → C p%16≠C (2*p)%16 → ∀u v:ℕ,0<u → u<v → u.Coprime v →
    ¬IsSquare (p*(2*u*v*(v-u)*(v+u)))
def H3 : Prop := let C:=fun m:ℕ=>((List.range (Nat.sqrt (4*m/3)+1)).flatMap fun a=>
    (List.range (a/2+1)).flatMap fun k=>let s:=m+k^2;let c:=s/a
      if 0<a ∧ s%a=0 ∧ a≤c ∧ a.Coprime ((2*k).gcd c) then
        (if 0<k ∧ 2*k<a ∧ a<c then [(a,k,false),(a,k,true)] else [(a,k,false)])
      else []).toFinset.card
  ∀p∈([241,353,401,449,769,977,1009,1201,1249,1361,1489,1553,1697,2017,2081,2113,2161,2273,2593,2609,2689,3041,3089,3169,3217,3313,3361,3617,3761,3793,4241,4273,4337,4513,4657,4673,5009,5297,5393,5521,5953,6113,6257,6689,6737,6833,6961,6977,7297,7393,7457,7649,7681,7793,7873,7937,8161,8273,8689,8849,8929,9041,9377,9697]:List ℕ),p.Prime ∧ p%16=1 ∧ C p%16≠C (2*p)%16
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
private theorem partition:∀p∈([241,353,401,449,769,977,1009,1201,1249,1361,1489,1553,1601,1697,2017,2081,2113,2161,2273,2593,2609,2689,3041,3089,3169,3217,3313,3361,3617,3761,3793,3889,4049,4241,4273,4337,4513,4657,4673,4801,5009,5153,5233,5297,5393,5441,5521,5569,5857,5953,6113,6257,6337,6529,6689,6737,6833,6961,6977,7121,7297,7393,7457,7649,7681,7793,7841,7873,7937,8161,8209,8273,8353,8369,8513,8609,8641,8689,8849,8929,9041,9137,9377,9473,9521,9601,9697]:List ℕ),p∈([1601,3889,4049,4801,5153,5233,5441,5569,5857,6337,6529,7121,7841,8209,8353,8369,8513,8609,8641,9137,9473,9521,9601]:List ℕ) ∨ p∈([241,353,401,449,769,977,1009,1201,1249,1361,1489,1553,1697,2017,2081,2113,2161,2273,2593,2609,2689,3041,3089,3169,3217,3313,3361,3617,3761,3793,4241,4273,4337,4513,4657,4673,5009,5297,5393,5521,5953,6113,6257,6689,6737,6833,6961,6977,7297,7393,7457,7649,7681,7793,7873,7937,8161,8273,8689,8849,8929,9041,9377,9697]:List ℕ):=by decide +kernel
end Arithmetic
theorem main:H1 → H2 → H3 → OMA.R_mo_191889_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1:=by
  intro rest qin classify p hp e f r s ef order rp sp size hit
  rcases partition p hp with left|done
  · exact rest p left e f r s ef order rp sp size hit
  · obtain ⟨pr,one,ne⟩:=classify p done
    have tri:=factors_give_triangle pr.pos ef rp sp (show IsSquare (outerValue e f r s) from hit)
    obtain ⟨u,v,up,uv,co,sq⟩:=(integral_parameter pr.pos).mp tri
    exact qin p pr one ne u v up uv co sq
end OMA.R_mo_191889_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
