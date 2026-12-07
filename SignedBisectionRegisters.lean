import BisectionCriterion
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
abbrev Registers := ℤ×ℤ×ℤ×ℤ
def encode (s:Box):Registers:=((s.b:ℤ),(s.d:ℤ),(s.m:ℤ)*s.a-(s.j:ℤ)*s.b,((s.j:ℤ)+1)*s.d-(s.m:ℤ)*s.c)
def midpoint (v:Registers):ℤ:= 2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
def left (v:Registers):Registers:=(v.1,v.1+v.2.1,2*v.2.2.1,-midpoint v)
def right (v:Registers):Registers:=(v.1+v.2.1,v.2.1,midpoint v,2*v.2.2.2)
def next (v:Registers) := if midpoint v ≤ 0 then left v else right v
def other (v:Registers) := if midpoint v ≤ 0 then right v else left v
def start:Registers:=(1237,697,607,302)
def registers:ℕ→Registers := Nat.rec start (fun _ v=>next v)
def possible (v:Registers):Prop:=v.2.2.1 ≤ v.1 ∧ v.2.2.2 ≤ v.2.1
instance (v:Registers):Decidable (possible v):=by unfold possible;infer_instance

theorem encode_left (s:Box):encode s.left=left (encode s):=by
  simp only [encode,Box.left,left,midpoint,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Prod.mk.injEq]
  exact ⟨trivial,trivial,by ring,by ring⟩
theorem encode_right (s:Box):encode s.right=right (encode s):=by
  simp only [encode,Box.right,right,midpoint,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Prod.mk.injEq]
  exact ⟨trivial,trivial,by ring,by ring⟩
theorem signed_decision (s:Box):midpoint (encode s) ≤ 0 ↔ takeLeft s:=by
  have id:midpoint (encode s) = (2:ℤ)*s.m*((s.a:ℤ)+s.c)-(2*(s.j:ℤ)+1)*((s.b:ℤ)+s.d):=by
    simp only [encode,midpoint];ring
  rw [id,sub_nonpos];unfold takeLeft;norm_cast

theorem encode_path (n:ℕ):encode (path n)=registers n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change encode (if takeLeft (path n) then _ else _) = next (registers n)
    rw [←ih];unfold next
    simp only [signed_decision]
    split <;> first | exact encode_left _ | exact encode_right _

def siblingBox (n:ℕ) := if takeLeft (path n) then (path n).right else (path n).left
theorem encode_sibling (n:ℕ):encode (siblingBox n)=other (registers n):=by
  rw [←encode_path];unfold other siblingBox;simp only [signed_decision]
  split <;> first | exact encode_left _ | exact encode_right _
theorem sibling_shape (n:ℕ):siblingBox n=mesh (16+n+1) (sibling n) ∧ sibling n < 2^(16+n+1):=by
  obtain ⟨eq,hi⟩:=shape n
  dsimp only [siblingBox,sibling]
  split
  · rw [mesh_right,←eq,pow_succ];exact ⟨rfl,by omega⟩
  · rw [mesh_left,←eq,pow_succ];exact ⟨rfl,by omega⟩

theorem possible_iff (s:Box):possible (encode s) ↔ s.a*s.m ≤ (s.j+1)*s.b ∧ s.j*s.d ≤ s.m*s.c:=by
  have eq:possible (encode s) ↔ (s.a:ℤ)*s.m ≤ ((s.j:ℤ)+1)*s.b ∧ (s.j:ℤ)*s.d ≤ (s.m:ℤ)*s.c:=by
    unfold possible encode
    simp only
    constructor <;> rintro ⟨l,r⟩ <;> constructor <;> nlinarith only [l,r]
  rw [eq];norm_cast

/-- The discarded child can survive only when the current Farey interval
contains the midpoint of the current dyadic interval. -/
theorem fork_iff (v:Registers) (pos:0 ≤ v.1+v.2.1) : possible (other v) ↔
    2*v.2.2.1 ≤ v.1 ∧ 2*v.2.2.2 ≤ v.2.1 :=by
  rcases v with ⟨b,d,l,h⟩
  change 0 ≤ b+d at pos
  unfold other midpoint
  split <;> rename_i which
  · change (2*l-2*h+d-b ≤ b+d ∧ 2*h ≤ d) ↔ 2*l ≤ b ∧ 2*h ≤ d
    dsimp only at which
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> omega
  · change (2*l ≤ b ∧ -(2*l-2*h+d-b) ≤ b+d) ↔ 2*l ≤ b ∧ 2*h ≤ d
    dsimp only at which
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> omega
#print axioms encode_path
#print axioms fork_iff
end MinkowskiSeparation.Bisection

