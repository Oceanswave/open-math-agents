import TerminalPrefix8192
import LocalRationalReduction
namespace MinkowskiSeparation.Strong
open MinkowskiLocalSlopes.Mesh.Orbit

def numerator (u v:ℕ) := terminal.a*u+terminal.c*v
def denominator (u v:ℕ) := terminal.b*u+terminal.d*v
def alpha := terminal.m*terminal.a-terminal.j*terminal.b
def gamma := terminal.m*terminal.c-terminal.j*terminal.d
def target (u v:ℕ) := alpha*u+gamma*v
def outside (w x y:ℕ) := w+y≤x ∨ w+x≤y

def separates (p q:ℕ) (z:ℕ×ℕ) := outside (2^z.2) (q*(z.1*q)) (q*(p*2^z.2))
def tailGap (u v:ℕ) := let z:=question v (u+v)
  let q:=denominator u v
  outside (terminal.m*2^z.2) (q*(q*z.1)) (q*(target u v*2^z.2))
def eventual_tail := ∃ B:ℕ, ∀ u v:ℕ,0<u → 0<v → B<u+v → tailGap u v

private theorem coefficients :
    alpha+terminal.j*terminal.b=terminal.m*terminal.a ∧
    gamma+terminal.j*terminal.d=terminal.m*terminal.c ∧
    terminal.b*gamma=terminal.d*alpha+terminal.m ∧ terminal.m=2^8192 ∧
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
  have code:=terminal_evaluates u v hu hv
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

private theorem question_laws : Laws question := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q;rw [question];simp
  · intro p q hp h;rw [question];simp [hp.ne',h]
  · intro p q hp h l
    dsimp only;conv_lhs=>rw [question]
    simp only [if_neg hp.ne',if_neg (not_le.mpr h),if_pos l]
  · intro p q hp h l
    dsimp only;conv_lhs=>rw [question]
    simp only [if_neg hp.ne',if_neg (not_le.mpr h),if_neg (not_le.mpr l)]

theorem residual_equivalence : OMA.R_oeis_a048820_R1_H3_R11.H1 ↔ eventual_tail := by
  constructor
  · intro full
    obtain ⟨B,h⟩:=full question question_laws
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
    exact (tail_exact question_laws hu hv).mp (h _ _ (high.trans_le fit) l r)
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
    obtain ⟨_,⟨u,v,hu,hv,pu,qv⟩,_⟩:=natural_witness_cell hQ l r bad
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
end MinkowskiSeparation.Strong

