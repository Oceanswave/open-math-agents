import OMAReductions.R_mo_191889_R1_H1_R1_H1_R1_H1_R1
/-! Of the 238 remaining prime parameters, 151 are congruent to 9 modulo 16. A quartic solution for one of these primes would give a rational triangle of area 2p and then a primitive half-angle solution. The unconditional noncongruence theorem is due to B. B. Lur'e and A. M. Poretsky (2018), Theorem 2.1. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H1_R1_H1_R1_H1_R1_H1_R1
def H1 : Prop := ∀b∈([241,353,401,449,769,977,1009,1201,1249,1361,1489,1553,1601,1697,2017,2081,2113,2161,2273,2593,2609,2689,3041,3089,3169,3217,3313,3361,3617,3761,3793,3889,4049,4241,4273,4337,4513,4657,4673,4801,5009,5153,5233,5297,5393,5441,5521,5569,5857,5953,6113,6257,6337,6529,6689,6737,6833,6961,6977,7121,7297,7393,7457,7649,7681,7793,7841,7873,7937,8161,8209,8273,8353,8369,8513,8609,8641,8689,8849,8929,9041,9137,9377,9473,9521,9601,9697]:List ℕ),∀e f r s:ℕ,e*f=2*b → e≤f → 0<r → 0<s → 256<r*s → ¬IsSquare ((e*r^2+f*s^2)^2+4*(e*r^2)*(f*s^2))
def H2 : Prop := ∀p:ℕ,p.Prime → p%16=9 → ∀u v:ℕ,0<u → u<v → u.Coprime v → ¬IsSquare (p*(2*u*v*(v-u)*(v+u)))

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
set_option maxRecDepth 24000 in
private theorem filteredList:([41,73,89,137,233,241,281,313,353,401,409,449,457,521,569,601,617,761,769,809,857,937,953,977,1009,1033,1049,1097,1129,1193,1201,1249,1289,1321,1361,1433,1481,1489,1553,1601,1609,1657,1697,1721,1753,1801,1913,1993,2017,2081,2089,2113,2137,2153,2161,2273,2281,2297,2377,2393,2441,2473,2521,2593,2609,2617,2633,2689,2713,2729,2777,2857,2953,2969,3001,3041,3049,3089,3169,3209,3217,3257,3313,3361,3433,3449,3529,3593,3617,3673,3761,3769,3793,3833,3881,3889,3929,4049,4057,4073,4153,4201,4217,4241,4273,4297,4337,4409,4441,4457,4513,4649,4657,4673,4729,4793,4801,4889,4937,4969,5009,5081,5113,5153,5209,5233,5273,5297,5393,5417,5441,5449,5521,5569,5641,5657,5689,5737,5801,5849,5857,5881,5897,5953,6073,6089,6113,6121,6217,6257,6329,6337,6361,6473,6521,6529,6553,6569,6689,6737,6761,6793,6833,6841,6857,6961,6977,7001,7121,7129,7177,7193,7297,7321,7369,7393,7417,7433,7457,7481,7529,7561,7577,7649,7673,7681,7753,7793,7817,7841,7873,7937,7993,8009,8089,8161,8209,8233,8273,8297,8329,8353,8369,8377,8513,8521,8537,8609,8641,8681,8689,8713,8761,8849,8929,8969,9001,9041,9049,9137,9161,9209,9241,9257,9337,9377,9433,9473,9497,9521,9601,9689,9697,9721,9769,9817,9833,9929]:List ℕ).filter (fun k=>k%16!=9)=([241,353,401,449,769,977,1009,1201,1249,1361,1489,1553,1601,1697,2017,2081,2113,2161,2273,2593,2609,2689,3041,3089,3169,3217,3313,3361,3617,3761,3793,3889,4049,4241,4273,4337,4513,4657,4673,4801,5009,5153,5233,5297,5393,5441,5521,5569,5857,5953,6113,6257,6337,6529,6689,6737,6833,6961,6977,7121,7297,7393,7457,7649,7681,7793,7841,7873,7937,8161,8209,8273,8353,8369,8513,8609,8641,8689,8849,8929,9041,9137,9377,9473,9521,9601,9697]:List ℕ):=by decide +kernel

private def primeCertificate (k:ℕ):Bool:=decide (k=41 ∨ k=73 ∨ k=89 ∨ 100<k ∧ k<10000 ∧ k.Coprime (Nat.factorial 100))

set_option maxRecDepth 8000 in
private theorem primeList:([41,73,89,137,233,241,281,313,353,401,409,449,457,521,569,601,617,761,769,809,857,937,953,977,1009,1033,1049,1097,1129,1193,1201,1249,1289,1321,1361,1433,1481,1489,1553,1601,1609,1657,1697,1721,1753,1801,1913,1993,2017,2081,2089,2113,2137,2153,2161,2273,2281,2297,2377,2393,2441,2473,2521,2593,2609,2617,2633,2689,2713,2729,2777,2857,2953,2969,3001,3041,3049,3089,3169,3209,3217,3257,3313,3361,3433,3449,3529,3593,3617,3673,3761,3769,3793,3833,3881,3889,3929,4049,4057,4073,4153,4201,4217,4241,4273,4297,4337,4409,4441,4457,4513,4649,4657,4673,4729,4793,4801,4889,4937,4969,5009,5081,5113,5153,5209,5233,5273,5297,5393,5417,5441,5449,5521,5569,5641,5657,5689,5737,5801,5849,5857,5881,5897,5953,6073,6089,6113,6121,6217,6257,6329,6337,6361,6473,6521,6529,6553,6569,6689,6737,6761,6793,6833,6841,6857,6961,6977,7001,7121,7129,7177,7193,7297,7321,7369,7393,7417,7433,7457,7481,7529,7561,7577,7649,7673,7681,7753,7793,7817,7841,7873,7937,7993,8009,8089,8161,8209,8233,8273,8297,8329,8353,8369,8377,8513,8521,8537,8609,8641,8681,8689,8713,8761,8849,8929,8969,9001,9041,9049,9137,9161,9209,9241,9257,9337,9377,9433,9473,9497,9521,9601,9689,9697,9721,9769,9817,9833,9929]:List ℕ).all primeCertificate=true:=by decide +kernel

private theorem cert_prime {k:ℕ} (h:primeCertificate k=true):k.Prime:=by
  rcases (of_decide_eq_true h) with rfl|rfl|rfl|⟨lo,hi,co⟩
  · norm_num1
  · norm_num1
  · norm_num1
  by_contra bad
  have sq:=Nat.minFac_sq_le_self (by omega : 0<k) bad
  have pr:=Nat.minFac_prime (show k≠1 by omega)
  have small:k.minFac≤100:=by nlinarith only [sq,hi]
  have div:=Nat.dvd_factorial pr.pos small
  have g:=Nat.dvd_gcd (Nat.minFac_dvd k) div
  rw [show k.gcd (Nat.factorial 100)=1 from co,Nat.dvd_one] at g
  exact pr.ne_one g

end Arithmetic

theorem main:H1 → H2 → OMA.R_mo_191889_R1_H1_R1_H1_R1_H1_R1.H1:=by
  intro remaining nine b mem e f r s ef ordered rp sp high sq
  by_cases n:b%16=9
  · have pr:b.Prime:=cert_prime (List.all_eq_true.mp primeList b mem)
    have tri:=factors_give_triangle pr.pos ef rp sp (show IsSquare (outerValue e f r s) from sq)
    obtain ⟨u,v,up,uv,co,hit⟩:=(integral_parameter pr.pos).mp tri
    exact nine b pr n u v up uv co hit
  · have h:b∈([241,353,401,449,769,977,1009,1201,1249,1361,1489,1553,1601,1697,2017,2081,2113,2161,2273,2593,2609,2689,3041,3089,3169,3217,3313,3361,3617,3761,3793,3889,4049,4241,4273,4337,4513,4657,4673,4801,5009,5153,5233,5297,5393,5441,5521,5569,5857,5953,6113,6257,6337,6529,6689,6737,6833,6961,6977,7121,7297,7393,7457,7649,7681,7793,7841,7873,7937,8161,8209,8273,8353,8369,8513,8609,8641,8689,8849,8929,9041,9137,9377,9473,9521,9601,9697]:List ℕ):=filteredList ▸ List.mem_filter.mpr ⟨mem,by simpa using n⟩
    exact remaining b h e f r s ef ordered rp sp high sq
end OMA.R_mo_191889_R1_H1_R1_H1_R1_H1_R1_H1_R1
