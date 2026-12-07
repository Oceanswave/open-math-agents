import SignedBisectionRegisters
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh
private theorem sizes (n:ℕ) : 0 < (path n).b ∧ (path n).b < (path n).m ∧
    0 < (path n).d ∧ (path n).d < (path n).m:=by
  induction n with
  | zero=>decide
  | succ n ih=>
    change (fun s:Box=>0 < s.b ∧ s.b < s.m ∧ 0 < s.d ∧ s.d < s.m) (if takeLeft (path n) then _ else _)
    split <;> simp only [Box.left,Box.right] <;> omega

private theorem no_middle_eq (n:ℕ) :
    2*(path n).m*((path n).a+(path n).c)≠(2*(path n).j+1)*((path n).b+(path n).d):=by
  intro eq
  let s:=path n
  have sc:s.m=2^(16+n):=congrArg Box.m (shape n).1
  have M:2*s.m=2^(16+n+1):=by rw [sc,pow_succ];omega
  have div:2^(16+n+1)∣(2*s.j+1)*(s.b+s.d):=by rw [←M,←eq];exact dvd_mul_right .. 
  have cop:(2^(16+n+1)).Coprime (2*s.j+1):=(Nat.coprime_two_left.mpr ⟨s.j,rfl⟩).pow_left _
  have small:=cop.dvd_of_dvd_mul_left div
  obtain ⟨bp,ub,dp,ud⟩:=sizes n
  have lim:=Nat.le_of_dvd (Nat.add_pos_left bp _) small
  change s.b < s.m at ub
  change s.d < s.m at ud
  change 2^(16+n) * 2 ≤ s.b+s.d at lim
  rw [←pow_succ,←M] at lim
  omega

theorem strict_signs (n:ℕ) : (path n).j*(path n).b < (path n).m*(path n).a ∧
    (path n).m*(path n).c < ((path n).j+1)*(path n).d:=by
  induction n with
  | zero=>decide
  | succ n ih=>
    let s:=path n
    change (fun t:Box=>t.j*t.b < t.m*t.a ∧ t.m*t.c < (t.j+1)*t.d) (if takeLeft s then _ else _)
    have neq:=no_middle_eq n
    change 2*s.m*(s.a+s.c)≠(2*s.j+1)*(s.b+s.d) at neq
    obtain ⟨l,r⟩:=ih
    change s.j*s.b < s.m*s.a at l
    change s.m*s.c < (s.j+1)*s.d at r
    split <;> rename_i dir
    · change 2*s.m*(s.a+s.c) ≤ (2*s.j+1)*(s.b+s.d) at dir
      exact ⟨by dsimp [Box.left];nlinarith only [l],lt_of_le_of_ne dir neq⟩
    · exact ⟨lt_of_not_ge dir,by dsimp [Box.right];nlinarith only [r]⟩

private theorem integral_midpoint (s:Box) (det:s.b*s.c=s.a*s.d+1)
    (L:s.j*s.b < s.m*s.a) (R:s.m*s.c < (s.j+1)*s.d) :
    (2*s.m*s.a ≤ (2*s.j+1)*s.b ∧ (2*s.j+1)*s.d ≤ 2*s.m*s.c) ↔
    ∃ u v:ℕ,s.b*u+s.d*v=2*s.m:=by
  let q:=2*s.m
  let p:=2*s.j+1
  constructor
  · rintro ⟨a,c⟩
    let u:=s.c*q-p*s.d
    let v:=s.b*p-s.a*q
    have h:p*s.d ≤ s.c*q:=by dsimp [p,q];nlinarith only [c]
    have k:s.a*q ≤ s.b*p:=by dsimp [p,q];nlinarith only [a]
    have eq1:u+p*s.d=s.c*q:=Nat.sub_add_cancel h
    have eq2:v+s.a*q=s.b*p:=Nat.sub_add_cancel k
    refine ⟨u,v,?_⟩
    change s.b*u+s.d*v=q
    nlinarith only [congrArg (s.b*·) eq1,congrArg (s.d*·) eq2,congrArg (·*q) det]
  · rintro ⟨u,v,eq⟩
    let t:=s.a*u+s.c*v
    have e:s.a*q+v=s.b*t:=by
      change s.b*u+s.d*v=q at eq
      dsimp [t];nlinarith only [congrArg (s.a*·) eq,congrArg (·*v) det]
    have h:s.d*t+u=s.c*q:=by
      change s.b*u+s.d*v=q at eq
      dsimp [t];nlinarith only [congrArg (s.c*·) eq,congrArg (·*u) det]
    have mid:t=2*s.j+1:=by
      have lt:2*s.j < t:=by
        by_contra! small
        have z:=Nat.mul_le_mul_left s.b small
        dsimp only [q] at e
        nlinarith only [z,e,L,Nat.zero_le v]
      have gt:t < 2*(s.j+1):=by
        by_contra! big
        have z:=Nat.mul_le_mul_left s.d big
        dsimp only [q] at h
        nlinarith only [z,h,R,Nat.zero_le u]
      omega
    rw [mid] at e h
    dsimp only [q] at e h
    constructor <;> nlinarith only [e,h,Nat.zero_le v,Nat.zero_le u]

theorem denominator_equation (n:ℕ) : possible (other (registers n)) ↔
    ∃ u v:ℕ,(path n).b*u+(path n).d*v=2^(16+n+1):=by
  let s:=path n
  rw [←encode_path,fork_iff _ (by dsimp [encode];positivity)]
  obtain ⟨eq,hi⟩:=shape n
  have sc:s.m=2^(16+n):=congrArg Box.m eq
  have det:s.b*s.c=s.a*s.d+1:=by
    have h:(mesh (16+n) s.j).b*(mesh (16+n) s.j).c=(mesh (16+n) s.j).a*(mesh (16+n) s.j).d+1:=oriented _ _ hi
    rw [←eq] at h;exact h
  obtain ⟨l,r⟩:=strict_signs n
  rw [show 2^(16+n+1)=2*s.m by rw [sc,pow_succ];omega,←integral_midpoint s det l r]
  change (2*((s.m:ℤ)*s.a-(s.j:ℤ)*s.b) ≤ s.b ∧ 2*(((s.j:ℤ)+1)*s.d-(s.m:ℤ)*s.c) ≤ s.d) ↔ _
  have cast:(2*s.m*s.a ≤ (2*s.j+1)*s.b ∧ (2*s.j+1)*s.d ≤ 2*s.m*s.c) ↔
      (2*(s.m:ℤ)*s.a ≤ (2*(s.j:ℤ)+1)*s.b ∧ (2*(s.j:ℤ)+1)*s.d ≤ 2*(s.m:ℤ)*s.c):=by norm_cast
  rw [cast]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> nlinarith only [a,b]
#print axioms denominator_equation
end MinkowskiSeparation.Bisection

