import OMAReductions.R_mo_191889_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib
/-! Eight semiprime areas are noncongruent at every height. We use the Lur'e–Poretsky prime-case descent after proving by modular tests that both odd prime factors must occur together. Credit: @Oceanswave. -/
namespace EightSemiprimeDescent
def quartic (u v:ℕ):ℕ:=2*u*v*(v-u)*(v+u)
def represented (b:ℕ):Prop:=∃u v:ℕ,0<u ∧ u<v ∧ u.Coprime v ∧ IsSquare (b*quartic u v)

theorem prime_forces_quartic {p b Q:ℕ} (prime:p.Prime) (sf:Squarefree b) (div:p∣b)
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
theorem squarefree_match {a b:ℕ} (sa:Squarefree a) (sb:Squarefree b) (sq:IsSquare (a*b)):a=b:=by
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

theorem remove_square {n t:ℕ} (ht:0<t) (sq:IsSquare (n*t^2)):IsSquare n:=by
  obtain ⟨w,e⟩:=sq
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨(w:ℚ)/t,?_⟩
  have t0:(t:ℚ)≠0:=by exact_mod_cast ht.ne'
  field_simp [t0]
  exact_mod_cast (show n*t^2=w^2 by simpa [pow_two] using e)

def normalized (b:ℕ):Prop:=∃u v:ℕ,0<u ∧ u<v ∧ u.Coprime v ∧ (v+u)%2=1 ∧ IsSquare (b*quartic u v)

theorem square_four {n:ℕ} (h:IsSquare (4*n)):IsSquare n:=by
  obtain ⟨w,e⟩:=h
  have d:2∣w*w:=e ▸ ⟨2*n,by ring⟩
  have dw:2∣w:=(Nat.prime_two.dvd_mul.mp d).elim id id
  obtain ⟨j,rfl⟩:=dw
  exact ⟨j,by nlinarith only [e]⟩

theorem normalized_iff {b:ℕ}:represented b ↔ normalized b:=by
  constructor
  · rintro ⟨u,v,up,uv,co,sq⟩
    by_cases odd:(v+u)%2=1
    · exact ⟨u,v,up,uv,co,odd,sq⟩
    have u1:u%2=1:=by
      by_contra! even
      have a:2∣u:=by omega
      have d:2∣v:=by omega
      have g:=Nat.dvd_gcd a d
      change u.gcd v=1 at co
      rw [co] at g;omega
    let a:=(v-u)/2
    let d:=(v+u)/2
    have A:2*a=v-u:=by dsimp[a];omega
    have D:2*d=v+u:=by dsimp[d];omega
    have add:d+a=v:=by omega
    have sub:d-a=u:=by omega
    have cop:a.Coprime d:=by
      apply Nat.coprime_of_dvd
      intro p pp pa pd
      have pu:p∣u:=sub ▸ Nat.dvd_sub pd pa
      have pv:p∣v:=add ▸ dvd_add pd pa
      have g:=Nat.dvd_gcd pu pv
      change u.gcd v=1 at co
      rw [co,Nat.dvd_one] at g
      exact pp.ne_one g
    have scale:b*quartic u v=4*(b*quartic a d):=by
      unfold quartic
      rw [←A,←D,sub,add];ring
    refine ⟨a,d,by omega,by omega,cop,by omega,square_four (scale ▸ sq)⟩
  · rintro ⟨u,v,up,uv,co,_,sq⟩
    exact ⟨u,v,up,uv,co,sq⟩

theorem quartic_coprimality {u v:ℕ} (uv:u<v) (co:u.Coprime v) (odd:(v+u)%2=1):
    u.Coprime (v-u) ∧ u.Coprime (v+u) ∧ v.Coprime (v-u) ∧ v.Coprime (v+u) ∧
    (v-u).Coprime (v+u):=by
  have A:u.Coprime (v-u):=(Nat.coprime_sub_self_right uv.le).mpr co
  have B:u.Coprime (v+u):=by simpa using co
  have C:v.Coprime (v-u):=by
    apply Nat.coprime_of_dvd
    intro p pp pv pd
    have h:p∣v-(v-u):=Nat.dvd_sub pv pd
    have pu:p∣u:=(show v-(v-u)=u by omega) ▸ h
    have g:=Nat.dvd_gcd pu pv
    rw [show u.gcd v=1 from co,Nat.dvd_one] at g
    exact pp.ne_one g
  have D:v.Coprime (v+u):=by simpa using co.symm
  refine ⟨A,B,C,D,Nat.coprime_of_dvd ?_⟩
  intro p pp pm ps
  have dbl:p∣2*u:=by
    rw [show 2*u=(v+u)-(v-u) by omega]
    exact Nat.dvd_sub ps pm
  rcases pp.dvd_mul.mp dbl with two|pu
  · have peq:= (Nat.dvd_prime Nat.prime_two).mp two
    rcases peq with one|two
    · exact pp.ne_one one
    · subst p;omega
  · have g:=Nat.dvd_gcd pu pm
    rw [show u.gcd (v-u)=1 from A,Nat.dvd_one] at g
    exact pp.ne_one g

theorem coprime_split_square {m k A B:ℕ} (sf:Squarefree m) (co:A.Coprime B)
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

/-- Products of primes congruent to ±1 modulo eight have square congruent to one modulo sixteen. -/
theorem square_residue_of_factors {n:ℕ} (nz:n≠0)
    (h:∀q:ℕ,q.Prime → q∣n → q%8=1 ∨ q%8=7):n^2%16=1:=by
  have one (a:ℕ) (ha:a%8=1 ∨ a%8=7):a^2%16=1:=by
    rw [pow_two,Nat.mul_mod]
    have b:=Nat.mod_lt a (by decide : 0<16)
    have bits:a%16%8=a%8:=by omega
    interval_cases a%16 <;> omega
  have prod (l:List ℕ) (all:∀a∈l,a^2%16=1):l.prod^2%16=1:=by
    induction l with
    | nil=>decide
    | cons a l ih=>
      rw [List.prod_cons,mul_pow,Nat.mul_mod,all a (by simp),ih (fun v hv=>all v (List.mem_cons_of_mem _ hv))]
  rw [←Nat.prod_primeFactorsList nz]
  exact prod _ (fun q hq=>one q (h q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)))

theorem quartic_sum_mod_sixteen {u v p x:ℕ} (co:u.Coprime v) (op:(u+v)%2=1)
    (xp:0<x) (eq:u^4+v^4=p*x^2):p%16=1:=by
  have odd:u^4%2+v^4%2=1:=by
    rw [Nat.pow_mod u,Nat.pow_mod v]
    rcases Nat.mod_two_eq_zero_or_one u with e|e <;> rcases Nat.mod_two_eq_zero_or_one v with d|d <;> simp [e,d] <;> omega
  have xmod:=square_residue_of_factors xp.ne' (fun q prime div=>by
    have two:q≠2:=by
      rintro rfl
      have d:2∣p*x^2:=dvd_mul_of_dvd_right (dvd_pow div (by decide)) _
      rw [←eq,Nat.dvd_iff_mod_eq_zero,Nat.add_mod] at d
      omega
    let:Fact q.Prime:=⟨prime⟩
    apply (ZMod.exists_sq_eq_two_iff two).mp
    have Z:(x:ZMod q)=0:=(ZMod.natCast_eq_zero_iff ..).mpr div
    have Q:(u:ZMod q)^4+v^4=0:=by
      have e:=congrArg (fun k:ℕ=>(k:ZMod q)) eq
      push_cast at e;simpa [Z] using e
    have V:(v:ZMod q)≠0:=by
      intro h
      have U:(u:ZMod q)=0:=by simpa [h] using Q
      have g:=Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff ..).mp U) ((ZMod.natCast_eq_zero_iff ..).mp h)
      rw [show u.gcd v=1 from co,Nat.dvd_one] at g
      exact prime.ne_one g
    let t:ZMod q:=(u:ZMod q)/v
    have T:t^4 = -1:=by dsimp[t];field_simp [V];linear_combination Q
    have nz:t≠0:=by rintro z;rw [z] at T;simp at T
    refine ⟨t+1/t,?_⟩
    field_simp [nz];linear_combination -T)
  have left:u^4%16+v^4%16=1:=by
    have bit (n:ℕ):n^4%16=n%2:=by
      rw [Nat.pow_mod]
      have a:=Nat.mod_lt n (by decide : 0<16)
      have b:n%16%2=n%2:=by omega
      interval_cases n%16 <;> omega
    rw [bit,bit];omega
  have check:=congrArg (fun t:ℕ=>t%16) eq
  change (u^4+v^4)%16=(p*x^2)%16 at check
  rw [Nat.add_mod,Nat.mul_mod,xmod,Nat.mul_one,Nat.mod_mod] at check
  omega

theorem norm_quartic_square_residue {u v p x:ℕ} {sg:ℤ} (co:u.Coprime v)
    (xp:0<x) (xo:x%2=1) (sign:sg=1 ∨ sg= -1)
    (eq:(u:ℤ)^4+4*v^4+12*sg*u^2*v^2=p*x^2):x^2%16=1:=by
  apply square_residue_of_factors xp.ne'
  intro q prime div
  have two:q≠2:=by rintro rfl;omega
  let:Fact q.Prime:=⟨prime⟩
  apply (ZMod.exists_sq_eq_two_iff two).mp
  have z:(x:ZMod q)=0:=(ZMod.natCast_eq_zero_iff ..).mpr div
  have E:(u:ZMod q)^4+4*v^4+12*(sg:ZMod q)*u^2*v^2=0:=by
    have h:=congrArg (fun z:ℤ=>(z:ZMod q)) eq
    push_cast at h;simpa [z] using h
  have V:(v:ZMod q)≠0:=by
    intro h
    have U:(u:ZMod q)=0:=by simpa [h] using E
    have g:=Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff ..).mp U) ((ZMod.natCast_eq_zero_iff ..).mp h)
    rw [show u.gcd v=1 from co,Nat.dvd_one] at g
    exact prime.ne_one g
  have T:(2:ZMod q)≠0:=by
    change ((2:ℕ):ZMod q)≠0
    intro h
    have d:q∣2:=(ZMod.natCast_eq_zero_iff 2 q).mp h
    exact two ((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left prime.ne_one)
  have Four:(4:ZMod q)≠0:=by
    have h:=mul_ne_zero T T
    norm_num at h ⊢;exact h
  refine ⟨((u:ZMod q)^2+6*sg*v^2)/(4*v^2),?_⟩
  field_simp [Four,V]
  rcases sign with rfl|rfl <;> push_cast at E ⊢ <;> linear_combination -E

theorem quartic_residue16 {u v p x:ℕ} {sg:ℤ} (uo:u%2=1)
    (xs:x^2%16=1) (sign:sg=1 ∨ sg= -1 ∧ v%2=0)
    (eq:(u:ℤ)^4+4*v^4+12*sg*u^2*v^2=p*x^2):p%16=1:=by
  have X:((x:ZMod 16)^2)=1:=by
    have g:((x^2:ℕ):ZMod 16)=((1:ℕ):ZMod 16):=(ZMod.natCast_eq_natCast_iff ..).mpr xs
    simpa using g
  have E:=congrArg (fun z:ℤ=>(z:ZMod 16)) eq
  push_cast at E
  rw [X,mul_one] at E
  have tab:∀i j:Fin 16,i.val%2=1 → (∀ s:Fin 2,(s.val=0 ∨ j.val%2=0) →
      (i.val:ZMod 16)^4+4*(j.val:ZMod 16)^4+
        12*(if s.val=0 then (1:ZMod 16) else -1)*i.val^2*j.val^2=1):=by decide +kernel
  let i:Fin 16:=⟨u%16,Nat.mod_lt _ (by decide)⟩
  let j:Fin 16:=⟨v%16,Nat.mod_lt _ (by decide)⟩
  have I:(i.val:ZMod 16)=u:=by dsimp[i];simp
  have J:(j.val:ZMod 16)=v:=by dsimp[j];simp
  have U:i.val%2=1:=by dsimp[i];omega
  have P:(p:ZMod 16)=1:=by
    rw [←E]
    rcases sign with rfl|⟨rfl,even⟩
    · simpa [I,J] using tab i j U 0 (Or.inl rfl)
    · have even':j.val%2=0:=by dsimp[j];omega
      simpa [I,J] using tab i j U 1 (Or.inr even')
  exact (ZMod.natCast_eq_natCast_iff p 1 16).mp P

theorem half_sum_difference {a b:ℕ} (lt:b<a) (ao:a%2=1) (bo:b%2=1) (co:a.Coprime b):
    ∃A B:ℕ,0<A ∧ 0<B ∧ A+B=a ∧ A+b=B ∧ A.Coprime B ∧ A%2≠B%2:=by
  let A:=(a-b)/2
  let B:=(a+b)/2
  have sum:A+B=a:=by dsimp[A,B];omega
  have diff:A+b=B:=by dsimp[A,B];omega
  refine ⟨A,B,by dsimp[A];omega,by dsimp[B];omega,sum,diff,?_,by omega⟩
  apply Nat.coprime_of_dvd
  intro q pr da db
  have qa:q∣a:=sum ▸ dvd_add da db
  have qb:q∣b:=(Nat.dvd_add_iff_right da).mpr (diff ▸ db)
  have g:=Nat.dvd_gcd qa qb
  rw [show a.gcd b=1 from co,Nat.dvd_one] at g
  exact pr.ne_one g

theorem factors_of_prime {a b p:ℕ} (pr:p.Prime) (h:a*b=p):
    (a=1 ∧ b=p) ∨ (a=p ∧ b=1):=by
  have d:a∣p:=⟨b,h.symm⟩
  rcases (Nat.dvd_prime pr).mp d with rfl|rfl
  · exact Or.inl ⟨rfl,by simpa using h⟩
  · exact Or.inr ⟨rfl,Nat.mul_left_cancel pr.pos (by simpa using h : a*b=a*1)⟩

theorem half_pair_coprime {A B e f r s:ℕ} (co:A.Coprime B) (a:A=e*r^2) (b:B=f*s^2):r.Coprime s:=by
  apply Nat.Coprime.of_dvd _ _ co
  · rw [a,pow_two];exact dvd_mul_of_dvd_right (dvd_mul_right r r) _
  · rw [b,pow_two];exact dvd_mul_of_dvd_right (dvd_mul_right s s) _

theorem split_unit_square {A B k:ℕ} (ap:0<A) (bp:0<B) (co:A.Coprime B) (eq:A*B=k^2):
    ∃r s:ℕ,0<r ∧ 0<s ∧ r.Coprime s ∧ A=r^2 ∧ B=s^2:=by
  obtain ⟨e,f,r,s,ef,_,rp,sp,a,b⟩:=coprime_split_square (m:=1) (by simp) co ap bp (by simpa using eq)
  have de:e∣1:=⟨f,ef.symm⟩
  obtain rfl:=Nat.dvd_one.mp de
  have one:f=1:=by simpa using ef
  subst f
  exact ⟨r,s,rp,sp,half_pair_coprime co a b,by simpa using a,by simpa using b⟩

theorem split_twice_square {A B k:ℕ} (ap:0<A) (bp:0<B) (co:A.Coprime B) (eq:A*B=2*k^2):
    ∃r s:ℕ,0<r ∧ 0<s ∧ r.Coprime s ∧
      ((A=r^2 ∧ B=2*s^2) ∨ (A=2*s^2 ∧ B=r^2)):=by
  obtain ⟨e,f,r,s,ef,_,rp,sp,a,b⟩:=coprime_split_square Nat.prime_two.squarefree co ap bp eq
  have c:=half_pair_coprime co a b
  rcases factors_of_prime Nat.prime_two ef with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨r,s,rp,sp,c,Or.inl ⟨by simpa using a,b⟩⟩
  · exact ⟨s,r,sp,rp,c.symm,Or.inr ⟨a,by simpa using b⟩⟩

theorem negative_weight_obstruction {u v p x:ℕ} (co:u.Coprime v) (uo:u%2=1) (vo:v%2=1)
    (sf:Squarefree p) (splitWeight:∀ e f:ℕ,e*f=p → e%8=7 → f%8≠7) (xp:0<x)
    (eq:(u:ℤ)^4+4*v^4-12*u^2*v^2=p*x^2):False:=by
  let S:=u^2+2*v^2
  let T:=4*u*v
  have pos:(0:ℤ)<p*x^2:=by exact_mod_cast (show 0<p*x^2 from Nat.mul_pos (Nat.pos_of_ne_zero sf.ne_zero) (pow_pos xp _))
  have prod:((S:ℤ)-(T:ℤ))*((S:ℤ)+T)=p*x^2:=by
    dsimp [S,T];push_cast;linear_combination eq
  have lt:T<S:=by
    have h:0<(S:ℤ)-(T:ℤ):=by
      rcases (mul_pos_iff.mp (prod.trans_gt pos)) with h|h
      · exact h.1
      · have h0:(0:ℤ)≤(S:ℤ)+T:=by positivity
        omega
    omega
  have cop:T.Coprime S:=by
    apply Nat.coprime_of_dvd
    intro q prime qt qs
    have nq:q≠2:=by
      rintro rfl
      change 2∣u^2+2*v^2 at qs
      have a:2∣u^2:=(Nat.dvd_add_iff_left (dvd_mul_right 2 _)).mpr qs
      exact (show ¬2∣u by omega) (Nat.prime_two.dvd_of_dvd_pow a)
    have U:q∣u ∨ q∣v:=by
      rcases prime.dvd_mul.mp qt with q4u|qv
      · rcases prime.dvd_mul.mp q4u with q4|qu
        · have q2:=prime.dvd_of_dvd_pow (show q∣2^2 from q4)
          exact (nq (((Nat.dvd_prime Nat.prime_two).mp q2).resolve_left prime.ne_one)).elim
        · exact Or.inl qu
      · exact Or.inr qv
    have both:q∣u ∧ q∣v:=by
      change q∣u^2+2*v^2 at qs
      rcases U with qu|qv
      · have h: q∣2*v^2:=(Nat.dvd_add_iff_right (dvd_pow qu (by decide))).mpr qs
        rcases prime.dvd_mul.mp h with q2|qv
        · exact (nq (((Nat.dvd_prime Nat.prime_two).mp q2).resolve_left prime.ne_one)).elim
        · exact ⟨qu,prime.dvd_of_dvd_pow qv⟩
      · have h:q∣u^2:=(Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (dvd_pow qv (by decide)) 2)).mpr qs
        exact ⟨prime.dvd_of_dvd_pow h,qv⟩
    have g:=Nat.dvd_gcd both.1 both.2
    rw [show u.gcd v=1 from co,Nat.dvd_one] at g
    exact prime.ne_one g
  have residues:S%8=3 ∧ T%8=4:=by
    have tab:∀i j:Fin 8,i.val%2=1 → j.val%2=1 →
        (i.val^2+2*j.val^2)%8=3 ∧ (4*i.val*j.val)%8=4:=by decide +kernel
    have g:=tab ⟨u%8,Nat.mod_lt _ (by decide)⟩ ⟨v%8,Nat.mod_lt _ (by decide)⟩ (by simpa using uo) (by simpa using vo)
    have U:Nat.ModEq 8 u (u%8):=by change u%8=(u%8)%8;simp
    have V:Nat.ModEq 8 v (v%8):=by change v%8=(v%8)%8;simp
    have h:Nat.ModEq 8 S ((u%8)^2+2*(v%8)^2):=(U.pow 2).add ((Nat.ModEq.refl 2).mul (V.pow 2))
    have h2:Nat.ModEq 8 T (4*(u%8)*(v%8)):=((Nat.ModEq.refl 4).mul U).mul V
    exact ⟨Eq.trans h g.1,Eq.trans h2 g.2⟩
  have par:(S+T)%2=1:=by omega
  have ab: (S-T)*(S+T)=p*x^2:=by exact_mod_cast (by simpa only [Nat.cast_sub lt.le,Nat.cast_add,Nat.cast_mul,Nat.cast_pow] using prod : ((S-T:ℕ):ℤ)*(S+T:ℕ)=p*x^2)
  obtain ⟨e,f,r,s,ef,_,_,_,a,b⟩:=coprime_split_square sf (quartic_coprimality lt cop par).2.2.2.2 (by omega) (by omega) ab
  have seven {a e r:ℕ} (res:a%8=7) (fac:a=e*r^2):e%8=7:=by
    have odd:r%2=1:=by
      by_contra! even
      have div:2∣r:=by omega
      have d:2∣a:=fac.symm ▸ dvd_mul_of_dvd_right (dvd_pow div (by decide)) e
      omega
    have sq:r^2%8=1:=by
      rw [Nat.pow_mod]
      have b:=Nat.mod_lt r (by decide : 0<8)
      have o:r%8%2=1:=by omega
      interval_cases r%8 <;> omega
    rwa [fac,Nat.mul_mod,sq,mul_one,Nat.mod_mod] at res
  exact splitWeight e f ef (seven (by omega) a) (seven (by omega) b)

theorem odd_negative_quartic {u v p x:ℕ} (co:u.Coprime v) (uo:u%2=1) (vo:v%2=1)
    (pr:p.Prime) (xp:0<x)
    (eq:(u:ℤ)^4+4*v^4-12*u^2*v^2=p*x^2):False:=by
  apply negative_weight_obstruction co uo vo pr.squarefree _ xp eq
  intro e f prod er fr
  rcases factors_of_prime pr prod with ⟨rfl,_⟩|⟨_,rfl⟩ <;> omega

theorem factors_given_witness {p u v:ℕ} (sf:Squarefree (2*p)) (up:0<u) (uv:u<v) (co:u.Coprime v)
    (odd:(v+u)%2=1) (sq:IsSquare (p*quartic u v)):
    ∃ A B C D x y z w:ℕ,A*B*C*D=2*p ∧ A*x^2=u ∧ B*y^2=v ∧ C*z^2=v-u ∧ D*w^2=v+u:=by
  obtain ⟨A,x,ap,xp,ea,sa⟩:=Nat.sq_mul_squarefree_of_pos up
  obtain ⟨B,y,bp,yp,eb,sb⟩:=Nat.sq_mul_squarefree_of_pos (up.trans uv)
  obtain ⟨C,z,cp,zp,ec,sc⟩:=Nat.sq_mul_squarefree_of_pos (Nat.sub_pos_of_lt uv)
  obtain ⟨D,w,dp,wp,ed,sd⟩:=Nat.sq_mul_squarefree_of_pos (Nat.add_pos_left (up.trans uv) u)
  rw [mul_comm] at ea eb ec ed
  have da:A∣u:=⟨_,ea.symm⟩
  have db:B∣v:=⟨_,eb.symm⟩
  have dc:C∣v-u:=⟨_,ec.symm⟩
  have dd:D∣v+u:=⟨_,ed.symm⟩
  obtain ⟨uc,ud,vc,vd,cd⟩:=quartic_coprimality uv co odd
  have ab':=Nat.Coprime.of_dvd da db co
  have abc':=(Nat.Coprime.of_dvd da dc uc).mul_left (Nat.Coprime.of_dvd db dc vc)
  have abcd':=((Nat.Coprime.of_dvd da dd ud).mul_left (Nat.Coprime.of_dvd db dd vd)).mul_left (Nat.Coprime.of_dvd dc dd cd)
  have fs:Squarefree (A*B*C*D):=(Nat.squarefree_mul abcd').mpr
    ⟨(Nat.squarefree_mul abc').mpr ⟨(Nat.squarefree_mul ab').mpr ⟨sa,sb⟩,sc⟩,sd⟩
  have eq:p*quartic u v=((2*p)*(A*B*C*D))*(x*y*z*w)^2:=by
    unfold quartic;rw [←ec,←ed,←ea,←eb];ring
  have cert:=squarefree_match sf fs (remove_square (t:=x*y*z*w) (by positivity) (eq ▸ sq))
  exact ⟨A,B,C,D,x,y,z,w,cert.symm,ea,eb,ec,ed⟩

theorem odd_weight {t p k n:ℕ} (pr:p.Prime) (mod:p%8=1) (div:t∣2*p) (eq:t*k^2=n) (o:n%2=1):
    n%8=1:=by
  have tOdd:t%2=1:=by
    by_contra! non
    have d:2∣t:=by omega
    have g:2∣n:=eq ▸ dvd_mul_of_dvd_left d _
    omega
  have ko:k%2=1:=by
    by_contra! non
    have d:2∣k:=by omega
    have g:2∣n:=eq ▸ dvd_mul_of_dvd_right (dvd_pow d (by decide)) _
    omega
  have odds:t.Coprime 2:=Nat.coprime_two_right.mpr (Nat.odd_iff.mpr tOdd)
  have td: t∣p:=odds.dvd_of_dvd_mul_left div
  have one:t%8=1:=by rcases (Nat.dvd_prime pr).mp td with rfl|rfl <;> omega
  have K:k^2%8=1:=by
    rw [Nat.pow_mod]
    have b:=Nat.mod_lt k (by decide : 0<8)
    have o:k%8%2=1:=by omega
    interval_cases k%8 <;> omega
  rw [←eq,Nat.mul_mod,one,K]

theorem prime_four_factors {a b c d p:ℕ} (pr:p.Prime) (eq:a*b*c*d=p):
    (a=p ∧ b=1 ∧ c=1 ∧ d=1) ∨ (a=1 ∧ b=p ∧ c=1 ∧ d=1) ∨
    (a=1 ∧ b=1 ∧ c=p ∧ d=1) ∨ (a=1 ∧ b=1 ∧ c=1 ∧ d=p):=by
  have one {x y:ℕ} (h:x*y=1):x=1 ∧ y=1:=by
    have e:x=1:=Nat.dvd_one.mp ⟨y,h.symm⟩
    exact ⟨e,by simpa [e] using h⟩
  rcases factors_of_prime pr eq with ⟨h,rfl⟩|⟨h,rfl⟩
  · obtain ⟨ab,rfl⟩:=one h
    obtain ⟨rfl,rfl⟩:=one ab
    exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩))
  rcases factors_of_prime pr h with ⟨ab,rfl⟩|⟨ab,rfl⟩
  · obtain ⟨rfl,rfl⟩:=one ab
    exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩))
  rcases factors_of_prime pr ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)
  · exact Or.inl ⟨rfl,rfl,rfl,rfl⟩

theorem primitive_prime_assignments {p u v:ℕ} (pr:p.Prime) (m:p%8=1) (sf:Squarefree (2*p))
    (up:0<u) (uv:u<v) (co:u.Coprime v) (odd:(v+u)%2=1) (sq:IsSquare (p*quartic u v)):
    ∃x y z w:ℕ,v%2=1 ∧ (v-u)%2=1 ∧
    ((u=2*p*x^2 ∧ v=y^2 ∧ v-u=z^2 ∧ v+u=w^2) ∨
     (u=2*x^2 ∧ v=p*y^2 ∧ v-u=z^2 ∧ v+u=w^2) ∨
     (u=2*x^2 ∧ v=y^2 ∧ v-u=p*z^2 ∧ v+u=w^2) ∨
     (u=2*x^2 ∧ v=y^2 ∧ v-u=z^2 ∧ v+u=p*w^2)):=by
  obtain ⟨A,B,C,D,x,y,z,w,eq,a,b,c,d⟩:=factors_given_witness sf up uv co odd sq
  have cd:C∣2*p:=⟨A*B*D,by rw [←eq];ring⟩
  have dd:D∣2*p:=⟨A*B*C,by rw [←eq];ring⟩
  have minus:(v-u)%2=1:=by omega
  have c8:=odd_weight pr m cd c minus
  have d8:=odd_weight pr m dd d odd
  have vo:v%2=1:=by omega
  have even:2∣A:=by
    have E:2∣A*B*C*D:=eq ▸ dvd_mul_right 2 p
    rcases Nat.prime_two.dvd_mul.mp E with abc|d2
    · rcases Nat.prime_two.dvd_mul.mp abc with ab|c2
      · rcases Nat.prime_two.dvd_mul.mp ab with ha|hb
        · exact ha
        · have h:2∣v:=b ▸ dvd_mul_of_dvd_left hb _;omega
      · have h:2∣v-u:=c ▸ dvd_mul_of_dvd_left c2 _;omega
    · have h:2∣v+u:=d ▸ dvd_mul_of_dvd_left d2 _;omega
  obtain ⟨e,rfl⟩:=even
  have eq':e*B*C*D=p:=by nlinarith only [eq]
  refine ⟨x,y,z,w,vo,minus,?_⟩
  rcases prime_four_factors pr eq' with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact Or.inl ⟨a.symm,by simpa using b.symm,by simpa using c.symm,by simpa using d.symm⟩
  · exact Or.inr (Or.inl ⟨by simpa using a.symm,b.symm,by simpa using c.symm,by simpa using d.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by simpa using a.symm,by simpa using b.symm,c.symm,by simpa using d.symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by simpa using a.symm,by simpa using b.symm,by simpa using c.symm,d.symm⟩))

def normalAt (p v:ℕ):Prop:=∃u:ℕ,0<u ∧ u<v ∧ u.Coprime v ∧ (v+u)%2=1 ∧ IsSquare (p*quartic u v)

theorem normalize_with_bound {b u v:ℕ} (up:0<u) (uv:u<v) (co:u.Coprime v) (sq:IsSquare (b*quartic u v)):
    ∃ V:ℕ,V≤v ∧ normalAt b V:=by
  by_cases odd:(v+u)%2=1
  · exact ⟨v,le_rfl,u,up,uv,co,odd,sq⟩
  have u1:u%2=1:=by
    by_contra! even
    have a:2∣u:=by omega
    have d:2∣v:=by omega
    have g:=Nat.dvd_gcd a d
    change u.gcd v=1 at co
    rw [co] at g;omega
  let a:=(v-u)/2
  let d:=(v+u)/2
  have A:2*a=v-u:=by dsimp[a];omega
  have D:2*d=v+u:=by dsimp[d];omega
  have add:d+a=v:=by omega
  have sub:d-a=u:=by omega
  have cop:a.Coprime d:=by
    apply Nat.coprime_of_dvd
    intro p pp pa pd
    have pu:p∣u:=sub ▸ Nat.dvd_sub pd pa
    have pv:p∣v:=add ▸ dvd_add pd pa
    have g:=Nat.dvd_gcd pu pv
    change u.gcd v=1 at co
    rw [co,Nat.dvd_one] at g
    exact pp.ne_one g
  have scale:b*quartic u v=4*(b*quartic a d):=by
    unfold quartic
    rw [←A,←D,sub,add];ring
  refine ⟨d,by dsimp[d];omega,a,by omega,by omega,cop,by omega,square_four (scale ▸ sq)⟩

theorem reduce_with_bound {p A B:ℕ} (ap:0<A) (ab:A<B) (sq:IsSquare (p*quartic A B)):
    ∃V:ℕ,V≤B ∧ normalAt p V:=by
  let g:=A.gcd B
  let a:=A/g
  let b:=B/g
  have gp:0<g:=Nat.gcd_pos_of_pos_left _ ap
  have ga:a*g=A:=Nat.div_mul_cancel (Nat.gcd_dvd_left A B)
  have gb:b*g=B:=Nat.div_mul_cancel (Nat.gcd_dvd_right A B)
  have apos:0<a:=by
    apply Nat.pos_of_ne_zero
    intro z
    have e:0=A:=by simpa only [z,zero_mul] using ga
    omega
  have lt:a<b:=by
    apply (Nat.mul_lt_mul_right gp).mp
    rwa [ga,gb]
  have eq:p*quartic A B=(p*quartic a b)*(g^2)^2:=by
    unfold quartic
    rw [←ga,←gb,←Nat.sub_mul];ring
  obtain ⟨V,small,ok⟩:=normalize_with_bound apos lt (Nat.coprime_div_gcd_div_gcd gp) (remove_square (by positivity : 0<g^2) (eq ▸ sq))
  exact ⟨V,small.trans (Nat.div_le_self ..),ok⟩

/-- When the even first factor has squarefree part 2p, the two outer roots produce a smaller parameter. -/
theorem principal_descent {p u v x y z w:ℕ} (bound:41≤p) (up:0<u) (uv:u<v)
    (a:u=2*p*x^2) (b:v=y^2) (c:v-u=z^2) (d:v+u=w^2):
    ∃ V:ℕ,V<v ∧ normalAt p V:=by
  have lo:z^2+u=v:=by omega
  have hi:v+u=w^2:=d
  have wz:z<w:=by nlinarith only [show z^2<w^2 by omega]
  have xp:0<x:=by
    by_contra! zero
    have h:x=0:=by omega
    simp only [h,zero_pow (by decide : 2≠0),mul_zero] at a
    omega
  have big:6≤y:=by
    have base:1≤x^2:=pow_pos xp _
    have h:=Nat.mul_le_mul (show 82≤2*p by omega) base
    by_contra! small
    have e:=Nat.mul_le_mul (show y≤5 by omega) (show y≤5 by omega)
    nlinarith only [h,e,a,b,uv]
  let A:=w-z
  let D:=w+z
  let B:=D+2*y
  have add:A+z=w:=by dsimp[A];omega
  have pos:0<A:=by dsimp[A];omega
  have ab:A<B:=by dsimp[A,B,D];omega
  have q:p*quartic A B=(4*p*x*B)^2:=by
    have ht:A*D=4*p*x^2:=by dsimp[D];rw [←add] at hi ⊢;nlinarith only [hi,lo,a]
    have sq:A^2+D^2=(2*y)^2:=by dsimp[D];rw [←add] at hi ⊢;nlinarith only [hi,lo,b]
    have diff:(B-A)*(B+A)=2*D*B:=by
      have e:B-A+A=B:=Nat.sub_add_cancel ab.le
      have eq:(B-A)*(B+A)+A^2=B^2:=by nth_rw 2 [←e];nlinarith only [congrArg (fun n:ℕ=>n^2) e,congrArg (fun n:ℕ=>n*A) e]
      dsimp[B] at eq ⊢
      nlinarith only [eq,sq]
    unfold quartic
    calc
      _=2*p*A*B*((B-A)*(B+A)):=by ring
      _=(4*p*x*B)^2:=by rw [diff];linear_combination (4*p*B^2)*ht
  obtain ⟨V,cap,holds⟩:=reduce_with_bound pos ab ⟨4*p*x*B,by simpa only [pow_two] using q⟩
  have wbound:w<2*y:=by nlinarith only [hi,b,uv,sq_nonneg y]
  have zbound:z<y:=by nlinarith only [lo,b,up]
  have cap':B<v:=by
    dsimp[B,D]
    have step:=Nat.mul_le_mul_right y big
    nlinarith only [wbound,zbound,step,b]
  exact ⟨V,cap.trans_lt cap',holds⟩

theorem root_odd_of_weight {p n k:ℕ} (h:n=p*k^2) (o:n%2=1):k%2=1:=by
  by_contra! notOdd
  have d:2∣k:=by omega
  have div:2∣n:=h.symm ▸ dvd_mul_of_dvd_right (dvd_pow d (by decide)) p
  omega

theorem coprime_square_roots {a b:ℕ} (co:(a^2).Coprime (b^2)):a.Coprime b:=
  Nat.Coprime.of_dvd (dvd_pow (dvd_refl a) (by decide)) (dvd_pow (dvd_refl b) (by decide)) co

theorem twice_square_gap {L l x:ℕ} (lt:l<L) (o:L%2=1) (o':l%2=1)
    (co:L.Coprime l) (gap:l^2+2*x^2=L^2):
    ∃r s:ℕ,r.Coprime s ∧ r%2=1 ∧ L^2=r^4+4*s^4+4*r^2*s^2 ∧ 2*x^2=8*r^2*s^2:=by
  obtain ⟨A,B,ap,bp,sum,diff,prim,_⟩:=half_sum_difference lt o o' co
  have g:A*B*2=x^2:=by rw [←sum,←diff] at gap;rw [←diff];nlinarith only [gap]
  have d:2∣x^2:=⟨A*B,by rw [←g];ring⟩
  obtain ⟨k,ext⟩:=Nat.prime_two.dvd_of_dvd_pow d
  have eq:A*B=2*k^2:=by rw [ext] at g;nlinarith only [g]
  obtain ⟨r,s,_,_,c,split⟩:=split_twice_square ap bp prim eq
  have step (a b:ℕ) (h:a+b=L) (prod:a*b*2=x^2) (ra:a=r^2) (sb:b=2*s^2):
      r%2=1 ∧ L^2=r^4+4*s^4+4*r^2*s^2 ∧ 2*x^2=8*r^2*s^2:=by
    rw [ra,sb] at h prod
    have ro:=root_odd_of_weight (p:=1) (n:=r^2) (k:=r) (by simp) (by omega)
    exact ⟨ro,by rw [←h];ring,by rw [←prod];ring⟩
  refine ⟨r,s,c,?_⟩
  rcases split with ⟨a,b⟩|⟨a,b⟩
  · exact step A B sum g a b
  · exact step B A (add_comm A B ▸ sum) (mul_comm A B ▸ g) b a

theorem prime_middle_square {p u v x y z w:ℕ} (up:0<u) (uv:u<v) (co:u.Coprime v)
    (odd:(v+u)%2=1) (minus:(v-u)%2=1) (a:u=2*x^2) (b:v=p*y^2)
    (c:v-u=z^2) (d:v+u=w^2):p%16=1:=by
  have cz: z%2=1:=root_odd_of_weight (p:=1) (by simpa using c) minus
  have cw: w%2=1:=root_odd_of_weight (p:=1) (by simpa using d) odd
  have cop: w.Coprime z:=coprime_square_roots (d ▸ c ▸ (quartic_coprimality uv co odd).2.2.2.2.symm)
  have gap:z^2+4*x^2=w^2:=by omega
  have wz:z<w:=by nlinarith only [gap,show z^2<w^2 by omega]
  obtain ⟨A,B,ap,bp,sum,diff,prim,_⟩:=half_sum_difference wz cw cz cop
  have prod:A*B=x^2:=by rw [←sum,←diff] at gap;rw [←diff];nlinarith only [gap]
  obtain ⟨r,s,_,_,rs,A',B'⟩:=split_unit_square ap bp prim prod
  have wsum:r^2+s^2=w:=by rwa [←A',←B']
  have op:(r+s)%2=1:=by
    have R:(r^2)%2=r%2:=by rw [Nat.pow_mod];rcases Nat.mod_two_eq_zero_or_one r with h|h <;> simp [h]
    have S:(s^2)%2=s%2:=by rw [Nat.pow_mod];rcases Nat.mod_two_eq_zero_or_one s with h|h <;> simp [h]
    omega
  have total:z^2+w^2=2*(p*y^2):=by omega
  have val:r^4+s^4=p*y^2:=by
    rw [←sum,←diff] at total
    rw [←diff] at B'
    nlinarith only [total,congrArg (fun n:ℕ=>n^2) A',congrArg (fun n:ℕ=>n^2) B']
  have yp:0<y:=by
    by_contra! zero
    have e:y=0:=by omega
    simp only [e,zero_pow (by decide : 2≠0),mul_zero] at b
    omega
  exact quartic_sum_mod_sixteen rs op yp val

theorem prime_upper_square {p u v x y z w:ℕ} (up:0<u) (uv:u<v) (co:u.Coprime v)
    (vo:v%2=1) (odd:(v+u)%2=1) (minus:(v-u)%2=1) (a:u=2*x^2) (b:v=y^2)
    (c:v-u=z^2) (d:v+u=p*w^2):p%16=1:=by
  have yo:y%2=1:=root_odd_of_weight (p:=1) (by simpa using b) vo
  have zo:z%2=1:=root_odd_of_weight (p:=1) (by simpa using c) minus
  have wo:w%2=1:=root_odd_of_weight d odd
  have cop:y.Coprime z:=coprime_square_roots (b ▸ c ▸ (quartic_coprimality uv co odd).2.2.1)
  have gap:z^2+2*x^2=y^2:=by omega
  have lt:z<y:=by nlinarith only [show z^2<y^2 by omega]
  obtain ⟨r,s,rs,ro,Y,X⟩:=twice_square_gap lt yo zo cop gap
  have q:r^4+4*s^4+12*r^2*s^2=p*w^2:=by nlinarith only [Y,X,a,b,d]
  have E:(r:ℤ)^4+4*s^4+12*(1:ℤ)*r^2*s^2=p*w^2:=by exact_mod_cast (by simpa using q : r^4+4*s^4+12*1*r^2*s^2=p*w^2)
  exact quartic_residue16 ro (norm_quartic_square_residue rs (by omega) wo (Or.inl rfl) E) (Or.inl rfl) E

theorem prime_lower_square {p u v x y z w:ℕ} (pr:p.Prime) (up:0<u) (uv:u<v) (co:u.Coprime v)
    (vo:v%2=1) (odd:(v+u)%2=1) (minus:(v-u)%2=1) (a:u=2*x^2) (b:v=y^2)
    (c:v-u=p*z^2) (d:v+u=w^2):p%16=1:=by
  have yo:y%2=1:=root_odd_of_weight (p:=1) (by simpa using b) vo
  have zo:z%2=1:=root_odd_of_weight c minus
  have wo:w%2=1:=root_odd_of_weight (p:=1) (by simpa using d) odd
  have cop:w.Coprime y:=coprime_square_roots (b ▸ d ▸ (quartic_coprimality uv co odd).2.2.2.1.symm)
  have gap:y^2+2*x^2=w^2:=by omega
  have lt:y<w:=by nlinarith only [show y^2<w^2 by omega]
  obtain ⟨r,s,rs,ro,W,X⟩:=twice_square_gap lt wo yo cop gap
  have q:r^4+4*s^4=p*z^2+12*r^2*s^2:=by nlinarith only [W,X,a,b,d,show v=p*z^2+u by omega]
  have iz:(r:ℤ)^4+4*s^4=p*z^2+12*r^2*s^2:=by exact_mod_cast q
  have E:(r:ℤ)^4+4*s^4+12*(-1:ℤ)*r^2*s^2=p*z^2:=by linarith only [iz]
  rcases Nat.mod_two_eq_zero_or_one s with se|so
  · exact quartic_residue16 ro (norm_quartic_square_residue rs (by omega) zo (Or.inr rfl) E) (Or.inr ⟨rfl,se⟩) E
  · exact (odd_negative_quartic rs ro so pr (p:=p) (x:=z) (by omega) (by linear_combination iz)).elim



structure Weights where
  a:ℕ
  b:ℕ
  c:ℕ
  d:ℕ
deriving DecidableEq, Repr

def factorPairs (n:ℕ):List (ℕ×ℕ):=
  (((List.range n).map (·+1)).filter (·∣n)).map fun d=>(d,n/d)

theorem pair_mem {n a b:ℕ} (np:0<n) (eq:a*b=n):(a,b)∈factorPairs n:=by
  have d:a∣n:=⟨b,eq.symm⟩
  have ap:0<a:=Nat.pos_of_ne_zero (by rintro rfl;simp at eq;omega)
  have limit:=Nat.le_of_dvd np d
  apply List.mem_map.mpr
  refine ⟨a,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),by omega⟩,decide_eq_true d⟩,?_⟩
  rw [←eq,Nat.mul_div_cancel_left _ ap]

def kernelWeights (n:ℕ):List Weights:=(factorPairs n).flatMap fun (a,t)=>
  (factorPairs t).flatMap fun (b,u)=>(factorPairs u).map fun (c,d)=>⟨a,b,c,d⟩

theorem weights_mem {n a b c d:ℕ} (np:0<n) (eq:a*b*c*d=n):⟨a,b,c,d⟩∈kernelWeights n:=by
  have pos:a*b*c*d>0:=eq ▸ np
  have bp:b>0:=Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right pos))
  have cp:c>0:=Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right pos)
  have dp:d>0:=Nat.pos_of_mul_pos_left pos
  apply List.mem_flatMap.mpr
  refine ⟨(a,b*c*d),pair_mem np (by simpa [mul_assoc] using eq),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(b,c*d),pair_mem (by positivity) (by ring),?_⟩
  exact List.mem_map.mpr ⟨(c,d),pair_mem (by positivity) rfl,rfl⟩

def squareClasses (m a:ℕ):List ℕ:=(List.range m).map fun t=>a*t^2%m

theorem class_mem {m a x n:ℕ} (modPos : 0 < m) (h:a*x^2=n):n%m∈squareClasses m a:=by
  refine List.mem_map.mpr ⟨x%m,List.mem_range.mpr (Nat.mod_lt _ modPos),?_⟩
  have X:Nat.ModEq m (x%m) x:=by change (x%m)%m=x%m;simp
  exact h ▸ (Nat.ModEq.refl a).mul (X.pow 2)

def locallyPossible (m:ℕ) (W:Weights):Bool:=
  let as:=squareClasses m W.a
  let bs:=squareClasses m W.b
  let cs:=squareClasses m W.c
  let ds:=squareClasses m W.d
  as.any fun u=>bs.any fun v=>
    decide ((u≠0 ∨ v≠0) ∧ (m≠8 ∨ (u+v)%2=1)) &&
      cs.any (fun c=>(u+c)%m==v) && ds.contains ((u+v)%m)

theorem locally_possible {m u v x y z w:ℕ} {W:Weights} (modPos : 1 < m)
    (uv:u<v) (co:u.Coprime v) (odd:(v+u)%2=1)
    (a:W.a*x^2=u) (b:W.b*y^2=v) (c:W.c*z^2=v-u) (d:W.d*w^2=v+u):
    locallyPossible m W=true:=by
  have M:0 < m:=by omega
  apply List.any_eq_true.mpr
  refine ⟨u%m,class_mem M a,List.any_eq_true.mpr ⟨v%m,class_mem M b,?_⟩⟩
  have nz:u%m≠0 ∨ v%m≠0:=by
    by_contra! no
    have g:=Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero no.1) (Nat.dvd_of_mod_eq_zero no.2)
    rw [show u.gcd v=1 from co,Nat.dvd_one] at g
    omega
  have parity:m≠8 ∨ (u%m+v%m)%2=1:=by
    by_cases h:m=8
    · subst m; exact Or.inr (by omega)
    · exact Or.inl h
  have U:Nat.ModEq m (u%m) u:=by change (u%m)%m=u%m;simp
  have V:Nat.ModEq m (v%m) v:=by change (v%m)%m=v%m;simp
  have C:Nat.ModEq m ((v-u)%m) (v-u):=by change ((v-u)%m)%m=(v-u)%m;simp
  have left:(u%m+(v-u)%m)%m=v%m:=by simpa only [Nat.ModEq,Nat.add_sub_of_le uv.le] using U.add C
  have right:(u%m+v%m)%m=(v+u)%m:=by simpa only [Nat.ModEq,add_comm v u] using U.add V
  simp only [Bool.and_eq_true,List.contains_iff_mem]
  exact ⟨⟨decide_eq_true ⟨nz,parity⟩,List.any_eq_true.mpr ⟨(v-u)%m,class_mem M c,beq_iff_eq.mpr left⟩⟩,right.symm ▸ class_mem M d⟩

def principalWeights (b:ℕ):List Weights:=[⟨2*b,1,1,1⟩,⟨2,b,1,1⟩,⟨2,1,b,1⟩,⟨2,1,1,b⟩]

def concentrated (b q:ℕ):Bool:=(kernelWeights (2*b)).all fun W=>
  !locallyPossible 8 W || !locallyPossible q W || (principalWeights b).contains W


theorem weighted_lower_square {p u v x y z w:ℕ} (sf:Squarefree p) (splitWeight:∀ e f:ℕ,e*f=p → e%8=7 → f%8≠7) (up:0<u) (uv:u<v) (co:u.Coprime v)
    (vo:v%2=1) (odd:(v+u)%2=1) (minus:(v-u)%2=1) (a:u=2*x^2) (b:v=y^2)
    (c:v-u=p*z^2) (d:v+u=w^2):p%16=1:=by
  have yo:y%2=1:=root_odd_of_weight (p:=1) (by simpa using b) vo
  have zo:z%2=1:=root_odd_of_weight c minus
  have wo:w%2=1:=root_odd_of_weight (p:=1) (by simpa using d) odd
  have cop:w.Coprime y:=coprime_square_roots (b ▸ d ▸ (quartic_coprimality uv co odd).2.2.2.1.symm)
  have gap:y^2+2*x^2=w^2:=by omega
  have lt:y<w:=by nlinarith only [show y^2<w^2 by omega]
  obtain ⟨r,s,rs,ro,W,X⟩:=twice_square_gap lt wo yo cop gap
  have q:r^4+4*s^4=p*z^2+12*r^2*s^2:=by nlinarith only [W,X,a,b,d,show v=p*z^2+u by omega]
  have iz:(r:ℤ)^4+4*s^4=p*z^2+12*r^2*s^2:=by exact_mod_cast q
  have E:(r:ℤ)^4+4*s^4+12*(-1:ℤ)*r^2*s^2=p*z^2:=by linarith only [iz]
  rcases Nat.mod_two_eq_zero_or_one s with se|so
  · exact quartic_residue16 ro (norm_quartic_square_residue rs (by omega) zo (Or.inr rfl) E) (Or.inr ⟨rfl,se⟩) E
  · exact (negative_weight_obstruction rs ro so sf splitWeight (x:=z) (by omega) (by linear_combination iz)).elim


def noSevenSplit (b:ℕ):Bool:=(factorPairs b).all fun (e,f)=>decide (e%8=7 → f%8≠7)

theorem concentrated_noncongruent {b q:ℕ} (big:41≤b) (nine:b%16=9) (qp:1<q)
    (sf:Squarefree (2*b)) (sb:Squarefree b) (divs:noSevenSplit b=true)
    (check:concentrated b q=true):¬represented b:=by
  have sep:∀e f:ℕ,e*f=b → e%8=7 → f%8≠7:=by
    intro e f ef
    exact of_decide_eq_true (List.all_eq_true.mp divs (e,f) (pair_mem (by omega) ef))
  have exclude:∀v:ℕ,¬normalAt b v:=by
    intro v
    induction v using Nat.strong_induction_on with
    | h v ih=>
      rintro ⟨u,up,uv,co,odd,sq⟩
      obtain ⟨A,B,C,D,x,y,z,w,ef,a,e,c,d⟩:=factors_given_witness sf up uv co odd sq
      let W:Weights:=⟨A,B,C,D⟩
      have member:W∈kernelWeights (2*b):=weights_mem (by omega) ef
      have first:=locally_possible (W:=W) (m:=8) (by decide) uv co odd a e c d
      have second:=locally_possible (W:=W) qp uv co odd a e c d
      have result:=List.all_eq_true.mp check W member
      simp only [first,second,Bool.not_true,Bool.false_or,List.contains_iff_mem] at result
      simp only [principalWeights,List.mem_cons,List.not_mem_nil,or_false] at result
      have minus:(v-u)%2=1:=by omega
      rcases result with eq|eq|eq|eq <;> change Weights.mk A B C D = _ at eq <;> cases eq
      · simp only [one_mul] at c d e
        obtain ⟨V,lt,norm⟩:=principal_descent big up uv a.symm e.symm c.symm d.symm
        exact ih V lt norm
      · simp only [one_mul] at c d
        have h:=prime_middle_square up uv co odd minus a.symm e.symm c.symm d.symm
        omega
      · simp only [one_mul] at d e
        have vo:v%2=1:=by omega
        have h:=weighted_lower_square sb sep up uv co vo odd minus a.symm e.symm c.symm d.symm
        omega
      · simp only [one_mul] at c e
        have vo:v%2=1:=by omega
        have h:=prime_upper_square up uv co vo odd minus a.symm e.symm c.symm d.symm
        omega
  rintro ⟨u,v,up,uv,co,sq⟩
  obtain ⟨V,_,h⟩:=normalize_with_bound up uv co sq
  exact exclude V h



def possibleDistinct (m:ℕ) (W:Weights):Bool:=
  let as:=(squareClasses m W.a).eraseDups
  let bs:=(squareClasses m W.b).eraseDups
  let cs:=(squareClasses m W.c).eraseDups
  let ds:=(squareClasses m W.d).eraseDups
  as.any fun u=>bs.any fun v=>
    decide ((u≠0 ∨ v≠0) ∧ (m≠8 ∨ (u+v)%2=1)) &&
      ds.contains ((u+v)%m) && cs.any (fun c=>(u+c)%m==v)

theorem possible_distinct_iff (m:ℕ) (W:Weights):possibleDistinct m W=true ↔ locallyPossible m W=true:=by
  simp only [possibleDistinct,locallyPossible,List.any_eq_true,List.contains_iff_mem,List.mem_eraseDups,
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  aesop

def checkedConcentration (b q:ℕ):Bool:=(kernelWeights (2*b)).all fun W=>
  (principalWeights b).contains W || !possibleDistinct 8 W || !possibleDistinct q W

theorem checked_concentration {b q:ℕ} (h:checkedConcentration b q=true):concentrated b q=true:=by
  apply List.all_eq_true.mpr
  intro W mem
  have hit:=List.all_eq_true.mp h W mem
  have equality (m:ℕ):possibleDistinct m W=locallyPossible m W:=Bool.eq_iff_iff.mpr (possible_distinct_iff m W)
  rw [equality,equality] at hit
  simp only [Bool.or_eq_true] at hit ⊢
  tauto



set_option maxRecDepth 96000 in
set_option maxHeartbeats 12000000 in
theorem noSemiprime697:¬represented 697:=
  concentrated_noncongruent (q:=17) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_concentration (by decide +kernel))

set_option maxRecDepth 96000 in
set_option maxHeartbeats 12000000 in
theorem noSemiprime1241:¬represented 1241:=
  concentrated_noncongruent (q:=17) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_concentration (by decide +kernel))

set_option maxRecDepth 96000 in
set_option maxHeartbeats 12000000 in
theorem noSemiprime3961:¬represented 3961:=
  concentrated_noncongruent (q:=17) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_concentration (by decide +kernel))

set_option maxRecDepth 96000 in
set_option maxHeartbeats 12000000 in
theorem noSemiprime3977:¬represented 3977:=
  concentrated_noncongruent (q:=41) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_concentration (by decide +kernel))

set_option maxRecDepth 96000 in
set_option maxHeartbeats 12000000 in
theorem noSemiprime5321:¬represented 5321:=
  concentrated_noncongruent (q:=17) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_concentration (by decide +kernel))

set_option maxRecDepth 96000 in
set_option maxHeartbeats 12000000 in
theorem noSemiprime7913:¬represented 7913:=
  concentrated_noncongruent (q:=41) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_concentration (by decide +kernel))

set_option maxRecDepth 96000 in
set_option maxHeartbeats 12000000 in
theorem noSemiprime8249:¬represented 8249:=
  concentrated_noncongruent (q:=73) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_concentration (by decide +kernel))

set_option maxRecDepth 96000 in
set_option maxHeartbeats 12000000 in
theorem noSemiprime8857:¬represented 8857:=
  concentrated_noncongruent (q:=17) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (checked_concentration (by decide +kernel))


end EightSemiprimeDescent

theorem OMA.solution:OMA.R_mo_191889_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2:=by
  intro b inside u v up uv co sq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact EightSemiprimeDescent.noSemiprime697 ⟨u,v,up,uv,co,sq⟩
  · exact EightSemiprimeDescent.noSemiprime1241 ⟨u,v,up,uv,co,sq⟩
  · exact EightSemiprimeDescent.noSemiprime3961 ⟨u,v,up,uv,co,sq⟩
  · exact EightSemiprimeDescent.noSemiprime3977 ⟨u,v,up,uv,co,sq⟩
  · exact EightSemiprimeDescent.noSemiprime5321 ⟨u,v,up,uv,co,sq⟩
  · exact EightSemiprimeDescent.noSemiprime7913 ⟨u,v,up,uv,co,sq⟩
  · exact EightSemiprimeDescent.noSemiprime8249 ⟨u,v,up,uv,co,sq⟩
  · exact EightSemiprimeDescent.noSemiprime8857 ⟨u,v,up,uv,co,sq⟩
