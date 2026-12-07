import EvaluateEveryMesh
import RationalJumpAudit
open private MinkowskiSeparation.Strong.question_laws from ResidualIntegerGap
namespace MinkowskiSeparation.Strong.Deep
open MinkowskiLocalSlopes.Mesh.Orbit
abbrev terminal := Jump.cell2000005
private theorem deep_evaluates : Evaluates terminal 2000005 :=
  evaluates_of_reach Jump.capture2000005.1 Jump.cell_dyadic_scale
def numerator (u v:ℕ) := terminal.a*u+terminal.c*v
def denominator (u v:ℕ) := terminal.b*u+terminal.d*v
def alpha := terminal.m*terminal.a-terminal.j*terminal.b
def gamma := terminal.m*terminal.c-terminal.j*terminal.d
def target (u v:ℕ) := alpha*u+gamma*v
def tailGap (u v:ℕ) := let z:=question v (u+v)
  let q:=denominator u v
  outside (terminal.m*2^z.2) (q*(q*z.1)) (q*(target u v*2^z.2))
def eventual_tail := ∃ B:ℕ, ∀ u v:ℕ,0<u → 0<v → B<u+v → tailGap u v

private theorem coefficients :
    alpha+terminal.j*terminal.b=terminal.m*terminal.a ∧
    gamma+terminal.j*terminal.d=terminal.m*terminal.c ∧
    terminal.b*gamma=terminal.d*alpha+terminal.m ∧ terminal.m=2^2000005 ∧
    0<terminal.b ∧ 0<terminal.d := by decide +kernel

theorem residual_determinant : terminal.b*gamma=terminal.d*alpha+terminal.m := coefficients.2.2.1

private theorem balance (u v:ℕ) :
    terminal.m*numerator u v=terminal.j*denominator u v+target u v := by
  obtain ⟨l,r,_⟩:=coefficients
  unfold numerator denominator target
  calc
    _=(terminal.m*terminal.a)*u+(terminal.m*terminal.c)*v:=by ring
    _=_:=by rw [←l,←r];ring

private theorem shift (s m a b:ℕ) : outside m (s+a) (s+b) ↔ outside m a b := by
  unfold outside;omega

theorem tail_exact {Q:ℕ→ℕ→ℕ×ℕ} (h:Laws Q) {u v:ℕ} (hu:0<u) (hv:0<v) :
    separates (numerator u v) (denominator u v) (Q (numerator u v) (denominator u v)) ↔ tailGap u v := by
  rw [unique_recursion h]
  have code:=deep_evaluates u v hu hv
  change question (numerator u v) (denominator u v)=_ at code
  rw [code]
  unfold separates tailGap
  dsimp only
  rw [pow_add,←coefficients.2.2.2.1]
  let q:=denominator u v
  let p:=numerator u v
  let z:=question v (u+v)
  let w:=2^z.2
  let s:=q*(terminal.j*q*w)
  have first : q*((terminal.j*w+z.1)*q)=s+q*(q*z.1):=by dsimp [s];ring
  have second : q*(p*(terminal.m*w))=s+q*(target u v*w):=by
    calc
      _=q*((terminal.m*p)*w):=by ring
      _=_:=by rw [show terminal.m*p=terminal.j*q+target u v from balance u v];dsimp [s];ring
  exact (show outside (terminal.m*w) (q*((terminal.j*w+z.1)*q)) (q*(p*(terminal.m*w))) ↔
      outside (terminal.m*w) (q*(q*z.1)) (q*(target u v*w)) from by rw [first,second,shift])

private theorem chamber {u v:ℕ} (hu:0<u) (hv:0<v) :
    27549*denominator u v<65536*numerator u v ∧ 65536*numerator u v<27550*denominator u v := by
  have cert : 27549*terminal.b<65536*terminal.a ∧ 27549*terminal.d<65536*terminal.c ∧
    65536*terminal.a<27550*terminal.b ∧ 65536*terminal.c<27550*terminal.d:=by decide +kernel
  obtain ⟨a,b,c,d⟩:=cert
  unfold denominator numerator
  constructor
  · nlinarith only [Nat.mul_lt_mul_of_pos_right a hu,Nat.mul_lt_mul_of_pos_right b hv]
  · nlinarith only [Nat.mul_lt_mul_of_pos_right c hu,Nat.mul_lt_mul_of_pos_right d hv]

theorem residual_equivalence : OMA.R_oeis_a048820_R1_H3_R11.H1 ↔ eventual_tail := by
  constructor
  · intro full
    obtain ⟨B,h⟩:=full question MinkowskiSeparation.Strong.question_laws
    refine ⟨B,?_⟩
    intro u v hu hv high
    obtain ⟨l,r⟩:=chamber hu hv
    have bpos:=coefficients.2.2.2.2.1
    have dpos:=coefficients.2.2.2.2.2
    have fit : u+v≤denominator u v:=by
      unfold denominator
      have ll:=Nat.mul_le_mul_right u bpos
      have rr:=Nat.mul_le_mul_right v dpos
      simp only [Nat.one_mul] at ll rr
      omega
    exact (tail_exact MinkowskiSeparation.Strong.question_laws hu hv).mp (h _ _ (high.trans_le fit) l r)
  · rintro ⟨B,h⟩ Q hQ
    let D:=max terminal.b terminal.d
    refine ⟨D*B,?_⟩
    intro p q high l r
    change separates p q (Q p q)
    by_contra fail
    have bad : let z:=Q p q
        q*(z.1*q)<2^z.2+q*(p*2^z.2) ∧ q*(p*2^z.2)<2^z.2+q*(z.1*q):=by
      unfold separates outside at fail
      exact ⟨lt_of_not_ge (fun e=>fail (Or.inl e)),lt_of_not_ge (fun e=>fail (Or.inr e))⟩
    obtain ⟨_,⟨u,v,hu,hv,pu,qv⟩,_⟩:=Jump.confined_integer Jump.capture2000005 hQ l r bad
    change p=numerator u v at pu
    change q=denominator u v at qv
    rw [pu,qv] at fail
    have large : B<u+v:=by
      by_contra! small
      have one:=Nat.mul_le_mul_right u (le_max_left terminal.b terminal.d)
      have two:=Nat.mul_le_mul_right v (le_max_right terminal.b terminal.d)
      have small':=Nat.mul_le_mul_left D small
      rw [Nat.mul_add] at small'
      change q=terminal.b*u+terminal.d*v at qv
      change terminal.b*u≤D*u at one
      change terminal.d*v≤D*v at two
      omega
    exact fail ((tail_exact hQ hu hv).mpr (h u v hu hv large))
#print axioms residual_equivalence
def primitive_tail := ∃ B:ℕ, ∀ u v:ℕ,0<u → 0<v → u.Coprime v → B<u+v → tailGap u v

private theorem pull_coprime {u v:ℕ} (cop:(numerator u v).Coprime (denominator u v)) :
    u.Coprime v := by
  change u.gcd v=1
  apply Nat.dvd_one.mp
  rw [←show (numerator u v).gcd (denominator u v)=1 from cop]
  apply Nat.dvd_gcd
  · exact dvd_add ((Nat.gcd_dvd_left u v).trans (dvd_mul_left u terminal.a))
      ((Nat.gcd_dvd_right u v).trans (dvd_mul_left v terminal.c))
  · exact dvd_add ((Nat.gcd_dvd_left u v).trans (dvd_mul_left u terminal.b))
      ((Nat.gcd_dvd_right u v).trans (dvd_mul_left v terminal.d))

theorem primitive_equivalence : OMA.R_oeis_a048820_R1_H3_R11.H1 ↔ primitive_tail := by
  constructor
  · intro full
    obtain ⟨B,all⟩:=residual_equivalence.mp full
    exact ⟨B,fun u v hu hv _ high=>all u v hu hv high⟩
  · rintro ⟨B,clear⟩ Q hQ
    let D:=max terminal.b terminal.d
    refine ⟨2^(D*B),?_⟩
    intro p q high l r
    change separates p q (Q p q)
    rw [unique_recursion hQ]
    by_contra bad
    have qp : 0<q:=by omega
    let g:=p.gcd q
    let a:=p/g
    let b:=q/g
    have gp : 0<g:=Nat.gcd_pos_of_pos_right p qp
    have pa : a*g=p:=Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have qb : b*g=q:=Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have cop : a.Coprime b:=Nat.coprime_div_gcd_div_gcd gp
    rw [←pa,←qb] at l r bad
    have low : 27549*b<65536*a:=Nat.lt_of_mul_lt_mul_right (by simpa only [Nat.mul_assoc] using l : (27549*b)*g<(65536*a)*g)
    have up : 65536*a<27550*b:=Nat.lt_of_mul_lt_mul_right (by simpa only [Nat.mul_assoc] using r : (65536*a)*g<(27550*b)*g)
    have reduced : ¬separates a b (question a b):=fun h=>bad (scale_separates gp h)
    have size:=(scaled_failure gp low up bad).2
    rw [qb] at size
    have close : let z:=question a b
        b*(z.1*b)<2^z.2+b*(a*2^z.2) ∧ b*(a*2^z.2)<2^z.2+b*(z.1*b):=
      ⟨lt_of_not_ge (fun e=>reduced (Or.inl e)),lt_of_not_ge (fun e=>reduced (Or.inr e))⟩
    obtain ⟨_,⟨u,v,hu,hv,au,bv⟩,_⟩:=Jump.confined_integer Jump.capture2000005 MinkowskiSeparation.Strong.question_laws low up close
    change a=numerator u v at au
    change b=denominator u v at bv
    rw [au,bv] at cop reduced
    have big : B<u+v:=by
      by_contra! small
      have ll:=Nat.mul_le_mul_right u (le_max_left terminal.b terminal.d)
      have rr:=Nat.mul_le_mul_right v (le_max_right terminal.b terminal.d)
      have cap:=Nat.mul_le_mul_left D small
      rw [Nat.mul_add] at cap
      change terminal.b*u≤D*u at ll
      change terminal.d*v≤D*v at rr
      change b=terminal.b*u+terminal.d*v at bv
      have bound : b≤D*B:=by omega
      exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) bound)) (high.trans size)
    exact reduced ((tail_exact MinkowskiSeparation.Strong.question_laws hu hv).mpr
      (clear u v hu hv (pull_coprime cop) big))
#print axioms primitive_equivalence
end MinkowskiSeparation.Strong.Deep
