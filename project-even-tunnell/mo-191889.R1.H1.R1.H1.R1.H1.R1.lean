import OMAReductions.R_mo_191889_R1_H1_R1_H1_R1
import Mathlib
/-!
# Ordered quartic covers for rational right triangles
A lowest-terms half-hypotenuse yields a progression of integral squares with positive common difference. The two factors of the lower difference after division by four are coprime. Their squarefree parts multiply to 2b. H1 excludes the resulting ordered quartic covers at large parameter product and H2 is the finite complementary range. Credit: @Oceanswave.
-/
namespace OMA.R_mo_191889_R1_H1_R1_H1_R1_H1_R1
def H1 : Prop := ∀b∈([41,73,89,137,233,241,281,313,353,401,409,449,457,521,569,601,617,761,769,809,857,937,953,977,1009,1033,1049,1097,1129,1193,1201,1249,1289,1321,1361,1433,1481,1489,1553,1601,1609,1657,1697,1721,1753,1801,1913,1993,2017,2081,2089,2113,2137,2153,2161,2273,2281,2297,2377,2393,2441,2473,2521,2593,2609,2617,2633,2689,2713,2729,2777,2857,2953,2969,3001,3041,3049,3089,3169,3209,3217,3257,3313,3361,3433,3449,3529,3593,3617,3673,3761,3769,3793,3833,3881,3889,3929,4049,4057,4073,4153,4201,4217,4241,4273,4297,4337,4409,4441,4457,4513,4649,4657,4673,4729,4793,4801,4889,4937,4969,5009,5081,5113,5153,5209,5233,5273,5297,5393,5417,5441,5449,5521,5569,5641,5657,5689,5737,5801,5849,5857,5881,5897,5953,6073,6089,6113,6121,6217,6257,6329,6337,6361,6473,6521,6529,6553,6569,6689,6737,6761,6793,6833,6841,6857,6961,6977,7001,7121,7129,7177,7193,7297,7321,7369,7393,7417,7433,7457,7481,7529,7561,7577,7649,7673,7681,7753,7793,7817,7841,7873,7937,7993,8009,8089,8161,8209,8233,8273,8297,8329,8353,8369,8377,8513,8521,8537,8609,8641,8681,8689,8713,8761,8849,8929,8969,9001,9041,9049,9137,9161,9209,9241,9257,9337,9377,9433,9473,9497,9521,9601,9689,9697,9721,9769,9817,9833,9929]:List ℕ),∀e f r s:ℕ,e*f=2*b → e≤f → 0<r → 0<s → 256<r*s → ¬IsSquare ((e*r^2+f*s^2)^2+4*(e*r^2)*(f*s^2))
def H2 : Prop := ∀b∈([41,73,89,137,233,241,281,313,353,401,409,449,457,521,569,601,617,761,769,809,857,937,953,977,1009,1033,1049,1097,1129,1193,1201,1249,1289,1321,1361,1433,1481,1489,1553,1601,1609,1657,1697,1721,1753,1801,1913,1993,2017,2081,2089,2113,2137,2153,2161,2273,2281,2297,2377,2393,2441,2473,2521,2593,2609,2617,2633,2689,2713,2729,2777,2857,2953,2969,3001,3041,3049,3089,3169,3209,3217,3257,3313,3361,3433,3449,3529,3593,3617,3673,3761,3769,3793,3833,3881,3889,3929,4049,4057,4073,4153,4201,4217,4241,4273,4297,4337,4409,4441,4457,4513,4649,4657,4673,4729,4793,4801,4889,4937,4969,5009,5081,5113,5153,5209,5233,5273,5297,5393,5417,5441,5449,5521,5569,5641,5657,5689,5737,5801,5849,5857,5881,5897,5953,6073,6089,6113,6121,6217,6257,6329,6337,6361,6473,6521,6529,6553,6569,6689,6737,6761,6793,6833,6841,6857,6961,6977,7001,7121,7129,7177,7193,7297,7321,7369,7393,7417,7433,7457,7481,7529,7561,7577,7649,7673,7681,7753,7793,7817,7841,7873,7937,7993,8009,8089,8161,8209,8233,8273,8297,8329,8353,8369,8377,8513,8521,8537,8609,8641,8681,8689,8713,8761,8849,8929,8969,9001,9041,9049,9137,9161,9209,9241,9257,9337,9377,9433,9473,9497,9521,9601,9689,9697,9721,9769,9817,9833,9929]:List ℕ),∀e f r s:ℕ,e*f=2*b → e≤f → 0<r → 0<s → r*s≤256 → ¬IsSquare ((e*r^2+f*s^2)^2+4*(e*r^2)*(f*s^2))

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

private theorem prime_forces_quartic {p b Q:ℕ} (prime:p.Prime) (sf:Squarefree b) (div:p∣b)
    (sq:IsSquare (b*Q)):p∣Q:=by
  obtain ⟨w,e⟩:=sq
  have first:p∣w:=by
    rcases prime.dvd_mul.mp (e ▸ (dvd_mul_of_dvd_left div Q)) with h|h <;> exact h
  obtain ⟨a,rfl⟩:=div
  obtain ⟨t,rfl⟩:=first
  have neq:¬p∣a:=fun d=>Nat.squarefree_iff_prime_squarefree.mp sf p prime (mul_dvd_mul_left p d)
  have eq:p*(a*Q)=p*(p*(t*t)):=by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using e
  have cancel:=Nat.mul_left_cancel (n:=p) prime.pos eq
  exact (prime.dvd_mul.mp (cancel ▸ dvd_mul_right p (t*t))).resolve_left neq

private theorem squarefree_match {a b:ℕ} (sa:Squarefree a) (sb:Squarefree b) (sq:IsSquare (a*b)):a=b:=by
  have eq:a.primeFactors=b.primeFactors:=by
    ext p
    rw [Nat.mem_primeFactors,Nat.mem_primeFactors]
    constructor
    · rintro ⟨pp,pa,_⟩
      exact ⟨pp,prime_forces_quartic pp sa pa sq,sb.ne_zero⟩
    · rintro ⟨pp,pb,_⟩
      exact ⟨pp,prime_forces_quartic pp sb pb (mul_comm a b ▸ sq),sa.ne_zero⟩
  calc
    a=∏p∈a.primeFactors,p:=(Nat.prod_primeFactors_of_squarefree sa).symm
    _=∏p∈b.primeFactors,p:=by rw [eq]
    _=b:=Nat.prod_primeFactors_of_squarefree sb

private theorem remove_square {n t:ℕ} (ht:0<t) (sq:IsSquare (n*t^2)):IsSquare n:=by
  obtain ⟨w,e⟩:=sq
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨(w:ℚ)/t,?_⟩
  have t0:(t:ℚ)≠0:=by exact_mod_cast ht.ne'
  field_simp [t0]
  exact_mod_cast (show n*t^2=w^2 by simpa [pow_two] using e)

/-- A common denominator for the three squares obtained from a rational triangle. -/
private def progression (b:ℕ):Prop:=∃x y z w:ℕ,0<x ∧ 0<z ∧ y.Coprime x ∧
  z^2+2*b*x^2=y^2 ∧ y^2+2*b*x^2=w^2

private theorem triangle_legs_differ {a d c:ℚ} (ap:0<a) (right:a^2+d^2=c^2):a≠d:=by
  rintro rfl
  have sq:IsSquare (2:ℕ):=Rat.isSquare_natCast_iff.mp ⟨c/a,by
    push_cast
    field_simp [ap.ne']
    nlinarith only [right]⟩
  obtain ⟨k,h⟩:=sq
  have small:k≤1:=by by_contra! big;nlinarith [Nat.zero_le (k-2), Nat.mul_le_mul big big]
  interval_cases k <;> omega

private theorem triangle_progression {b:ℕ} (bp:0<b):triangle b ↔ progression b:=by
  have bq:0<(b:ℚ):=by exact_mod_cast bp
  constructor
  · rintro ⟨a,d,c,ap,dp,cp,right,area⟩
    let t:=c/2
    let x:=t.den
    let y:=t.num.natAbs
    have tp:0<t:=by dsimp[t];positivity
    have xp:0<x:=t.den_pos
    have xq:0<(x:ℚ):=by exact_mod_cast xp
    have un:(y:ℤ)=t.num:=Int.natAbs_of_nonneg (Rat.num_pos.mpr tp).le
    have frac:(y:ℚ)/x=t:=by
      have e:(y:ℚ)=(t.num:ℚ):=by exact_mod_cast un
      rw [e];exact t.num_div_den
    have yc:(y:ℚ)=c*(x:ℚ)/2:=by
      have h:=(div_eq_iff xq.ne').mp frac
      dsimp[t] at h;linarith
    have lower:((y:ℚ)^2-2*b*x^2)=((a-d)*x/2)^2:=by
      rw [yc]
      linear_combination (-(x:ℚ)^2/4)*right + ((x:ℚ)^2/2)*area
    have upper:((y:ℚ)^2+2*b*x^2)=((a+d)*x/2)^2:=by
      rw [yc]
      linear_combination (-(x:ℚ)^2/4)*right - ((x:ℚ)^2/2)*area
    have lp:0<(y:ℚ)^2-2*b*x^2:=by
      rw [lower];exact sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (triangle_legs_differ ap right)) xq.ne') (by norm_num))
    have lt:2*b*x^2<y^2:=by exact_mod_cast (sub_pos.mp lp)
    have lo:IsSquare (y^2-2*b*x^2):=Rat.isSquare_natCast_iff.mp ⟨_,by
      push_cast [Nat.cast_sub lt.le];simpa [←sq] using lower⟩
    have hi:IsSquare (y^2+2*b*x^2):=Rat.isSquare_natCast_iff.mp ⟨_,by
      push_cast;simpa [←sq] using upper⟩
    obtain ⟨z,hz⟩:=lo
    obtain ⟨w,hw⟩:=hi
    rw [←sq] at hz hw
    refine ⟨x,y,z,w,xp,?_,t.reduced,by omega,hw⟩
    by_contra! zero
    have zz:z=0:=by omega
    rw [zz] at hz;simp at hz;omega
  · rintro ⟨x,y,z,w,xp,zp,co,hz,hw⟩
    have xq:0<(x:ℚ):=by exact_mod_cast xp
    have zq:0<(z:ℚ):=by exact_mod_cast zp
    have leftq:(z:ℚ)^2+2*b*x^2=y^2:=by exact_mod_cast hz
    have rightq:(y:ℚ)^2+2*b*x^2=w^2:=by exact_mod_cast hw
    have room:0<(b:ℚ)*(x:ℚ)^2:=by positivity
    have wz:(z:ℚ)<w:=by nlinarith [sq_nonneg ((w:ℚ)-z),show 0≤(w:ℚ) by positivity]
    have yp:0<(y:ℚ):=by nlinarith [show 0≤(y:ℚ) by positivity,sq_pos_of_pos zq]
    refine ⟨((w:ℚ)-z)/x,((w:ℚ)+z)/x,2*(y:ℚ)/x,div_pos (sub_pos.mpr wz) xq,by positivity,by positivity,?_,?_⟩
    · field_simp [xq.ne'];nlinarith only [leftq,rightq]
    · field_simp [xq.ne'];linear_combination -leftq-rightq

private theorem numerator_coprime {n x y z:ℕ} (sf:Squarefree n) (co:y.Coprime x)
    (eq:z^2+n*x^2=y^2):n.Coprime y:=by
  apply Nat.coprime_of_dvd
  intro p pp pn py
  have py2:p^2 ∣ y^2:=pow_dvd_pow_of_dvd py 2
  have py':p∣y^2:=dvd_pow py (by decide)
  have pd:p∣n*x^2:=dvd_mul_of_dvd_left pn _
  have pz':p∣z^2:=(Nat.dvd_add_iff_left pd).mpr (eq ▸ py')
  have pz:p∣z:=pp.dvd_of_dvd_pow pz'
  have pz2:p^2∣z^2:=pow_dvd_pow_of_dvd pz 2
  have both:p^2∣n*x^2:=(Nat.dvd_add_iff_right pz2).mpr (eq ▸ py2)
  have px: p.Coprime x:=Nat.Coprime.of_dvd_left py co
  exact Nat.squarefree_iff_prime_squarefree.mp sf p pp (by simpa only [pow_two] using ((px.pow_left 2).pow_right 2).dvd_of_dvd_mul_right both)

private theorem progression_parity {b x y z w:ℕ} (odd:b%2=1) (cop:y.Coprime x)
    (lo:z^2+2*b*x^2=y^2) (hi:y^2+2*b*x^2=w^2):
    x%2=0 ∧ y%2=1 ∧ z%2=1 ∧ w%2=1:=by
  have mod_low:=congrArg (fun n:ℕ=>n%4) lo
  have eqb:2*b%4=2:=by omega
  have sq4 (a:ℕ):a^2%4=a%2:=by
    rw [pow_two,Nat.mul_mod]
    have h:=Nat.mod_lt a (by decide : 0<4)
    have v:a%4%2=a%2:=by omega
    interval_cases a%4 <;> omega
  rw [Nat.add_mod,Nat.mul_mod (2*b),eqb,sq4,sq4,sq4] at mod_low
  have even:x%2=0:=by omega
  have y1:y%2=1:=by
    by_contra! h
    have d:2∣y.gcd x:=Nat.dvd_gcd (by omega) (by omega)
    change y.gcd x=1 at cop
    rw [cop] at d;omega
  have mod_hi:=congrArg (fun n:ℕ=>n%4) hi
  rw [Nat.add_mod,Nat.mul_mod (2*b),eqb,sq4,sq4,sq4] at mod_hi
  exact ⟨even,y1,by omega,by omega⟩

private theorem coprime_split_square {m k A B:ℕ} (sf:Squarefree m) (co:A.Coprime B)
    (ap:0<A) (bp:0<B) (eq:A*B=m*k^2):
    ∃ e f r s:ℕ,e*f=m ∧ r*s=k ∧ 0<r ∧ 0<s ∧ A=e*r^2 ∧ B=f*s^2:=by
  obtain ⟨e,r,ep,rp,ea,se⟩:=Nat.sq_mul_squarefree_of_pos ap
  obtain ⟨f,s,fp,sp,eb,ss⟩:=Nat.sq_mul_squarefree_of_pos bp
  rw [mul_comm] at ea eb
  have da:e∣A:=⟨_,ea.symm⟩
  have db:f∣B:=⟨_,eb.symm⟩
  have sf':Squarefree (e*f):=(Nat.squarefree_mul (Nat.Coprime.of_dvd da db co)).mpr ⟨se,ss⟩
  have mul:(e*f)*(r*s)^2=m*k^2:=by rw [←eq,←ea,←eb];ring
  have match_:e*f=m:=by
    apply squarefree_match sf' sf
    apply remove_square (t:=r*s) (by positivity)
    refine ⟨m*k,?_⟩
    calc
      _=m*((e*f)*(r*s)^2):=by ring
      _=_:=by rw [mul];ring
  rw [match_] at mul
  have en:=Nat.mul_left_cancel (n:=m) (Nat.pos_of_ne_zero sf.ne_zero) mul
  have same:r*s=k:=by nlinarith only [en,Nat.zero_le (r*s),Nat.zero_le k]
  exact ⟨e,f,r,s,match_,same,rp,sp,ea.symm,eb.symm⟩

/-- Factors of the common difference determine the outer square. -/
private theorem progression_factors {b x y z w:ℕ} (bp:0<b) (sf:Squarefree (2*b)) (odd:b%2=1)
    (xp:0<x) (zp:0<z) (co:y.Coprime x) (lo:z^2+2*b*x^2=y^2) (hi:y^2+2*b*x^2=w^2):
    ∃e f r s:ℕ,e*f=2*b ∧ 2*(r*s)=x ∧ 0<r ∧ 0<s ∧
      let A:=e*r^2;let B:=f*s^2;w^2=(A+B)^2+4*A*B:=by
  obtain ⟨xe,yo,zo,wo⟩:=progression_parity odd co lo hi
  let A:=(y-z)/2
  let B:=(y+z)/2
  let k:=x/2
  have yp:z<y:=by nlinarith [show 0<2*b*x^2 by positivity]
  have e1:A+B=y:=by dsimp[A,B];omega
  have e2:A+z=B:=by dsimp[A,B];omega
  have X:2*k=x:=by dsimp[k];omega
  have ap:0<A:=by dsimp[A];omega
  have bp':0<B:=by omega
  have eq:A*B=(2*b)*k^2:=by
    rw [←e1,←X,←e2] at lo
    rw [←e2]
    nlinarith only [lo]
  have prim:A.Coprime B:=by
    apply Nat.coprime_of_dvd
    intro p pp pa pd
    have py:p∣y:=e1 ▸ dvd_add pa pd
    have pz:p∣z:=(Nat.dvd_add_iff_right pa).mpr (e2 ▸ pd)
    have py2:p∣y^2:=dvd_pow py (by decide)
    have pz2:p∣z^2:=dvd_pow pz (by decide)
    have pm:p∣2*b*x^2:=(Nat.dvd_add_iff_right pz2).mpr (lo ▸ py2)
    have c:y.Coprime (2*b*x^2):=(numerator_coprime sf co lo).symm.mul_right (co.pow_right 2)
    have d:=Nat.dvd_gcd py pm
    rw [show y.gcd (2*b*x^2)=1 from c,Nat.dvd_one] at d
    exact pp.ne_one d
  obtain ⟨e,f,r,s,ef,rs,rp,sp,ea,eb⟩:=coprime_split_square sf prim ap bp' eq
  refine ⟨e,f,r,s,ef,rs ▸ X,rp,sp,?_⟩
  dsimp only
  rw [←ea,←eb,e1,←hi,←X]
  nlinarith only [eq]

private def outerValue (e f r s:ℕ):ℕ:=
  let A:=e*r^2
  let B:=f*s^2
  (A+B)^2+4*A*B

private theorem ordered_factors {b e f r s:ℕ} (ef:e*f=2*b) (rp:0<r) (sp:0<s)
    (sq:IsSquare (outerValue e f r s)):∃i j u v:ℕ,i*j=2*b ∧ i≤j ∧ 0<u ∧ 0<v ∧
        u*v=r*s ∧ IsSquare (outerValue i j u v):=by
  rcases le_total e f with h|h
  · exact ⟨e,f,r,s,ef,h,rp,sp,rfl,sq⟩
  · refine ⟨f,e,s,r,by rwa [mul_comm],h,sp,rp,mul_comm _ _,?_⟩
    convert sq using 1
    unfold outerValue;ring

set_option maxRecDepth 26000 in
private theorem coefficients:∀b∈([41,73,89,137,233,241,281,313,353,401,409,449,457,521,569,601,617,761,769,809,857,937,953,977,1009,1033,1049,1097,1129,1193,1201,1249,1289,1321,1361,1433,1481,1489,1553,1601,1609,1657,1697,1721,1753,1801,1913,1993,2017,2081,2089,2113,2137,2153,2161,2273,2281,2297,2377,2393,2441,2473,2521,2593,2609,2617,2633,2689,2713,2729,2777,2857,2953,2969,3001,3041,3049,3089,3169,3209,3217,3257,3313,3361,3433,3449,3529,3593,3617,3673,3761,3769,3793,3833,3881,3889,3929,4049,4057,4073,4153,4201,4217,4241,4273,4297,4337,4409,4441,4457,4513,4649,4657,4673,4729,4793,4801,4889,4937,4969,5009,5081,5113,5153,5209,5233,5273,5297,5393,5417,5441,5449,5521,5569,5641,5657,5689,5737,5801,5849,5857,5881,5897,5953,6073,6089,6113,6121,6217,6257,6329,6337,6361,6473,6521,6529,6553,6569,6689,6737,6761,6793,6833,6841,6857,6961,6977,7001,7121,7129,7177,7193,7297,7321,7369,7393,7417,7433,7457,7481,7529,7561,7577,7649,7673,7681,7753,7793,7817,7841,7873,7937,7993,8009,8089,8161,8209,8233,8273,8297,8329,8353,8369,8377,8513,8521,8537,8609,8641,8681,8689,8713,8761,8849,8929,8969,9001,9041,9049,9137,9161,9209,9241,9257,9337,9377,9433,9473,9497,9521,9601,9689,9697,9721,9769,9817,9833,9929]:List ℕ),0<b ∧ Squarefree (2*b) ∧ b%2=1:=by decide +kernel

end Arithmetic

theorem main : H1 → H2 → OMA.R_mo_191889_R1_H1_R1_H1_R1.H1 := by
  intro high low b bm u v up uv co _ sq
  obtain ⟨bp,sf,odd⟩:=coefficients b bm
  have rep:represented b:=⟨u,v,up,uv,co,sq⟩
  obtain ⟨x,y,z,w,xp,zp,yx,lo,hi⟩:=(triangle_progression bp).mp ((integral_parameter bp).mpr rep)
  obtain ⟨e,f,r,s,ef,X,rp,sp,W⟩:=progression_factors bp sf odd xp zp yx lo hi
  have square:IsSquare (outerValue e f r s):=⟨w,by simpa only [outerValue,pow_two] using W.symm⟩
  obtain ⟨i,j,v',w',ij,order,vp,wp,_,hit⟩:=ordered_factors ef rp sp square
  by_cases large:256<v'*w'
  · exact high b bm i j v' w' ij order vp wp large hit
  · exact low b bm i j v' w' ij order vp wp (le_of_not_gt large) hit
end OMA.R_mo_191889_R1_H1_R1_H1_R1_H1_R1
