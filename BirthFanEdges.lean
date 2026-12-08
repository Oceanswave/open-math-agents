import BirthFanDisplacement
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh

def inner (b h:ℕ):Prop:=13*2^(b+1)<2*h+1 ∧ 2*h+1<14*2^(b+1)
def level (b:ℕ):ℕ:=5+(b+1)
def anchor (h:ℕ):ℕ:=2*h+1
def neighbor (h:ℕ) (right:Bool):ℕ:=if right then 2*h+2 else 2*h
def qden (b h:ℕ):ℕ:=den (level b) (anchor h)
def dden (b h:ℕ) (right:Bool):ℕ:=den (level b) (neighbor h right)
def edgeAt (b h:ℕ) (right:Bool) (t:ℕ):Prop:=
  let J:=2^t*anchor h
  reversedEdge (level b+t) (if right then J else J-1)
noncomputable def signedDisp (b h:ℕ) (right:Bool):ℝ:=
  if right then disp (level b) (anchor h) else -disp (level b) (anchor h)

theorem inner_fit {b h:ℕ} (win:inner b h):2*h+1<2^(level b):=win.2.trans_le (seed_fits _)
theorem neighbor_bound {b h:ℕ} (win:inner b h) (side:Bool):dden b h side≤qden b h := by
  have sz:=inner_fit win
  change 2*h+1<2^((5+b)+1) at sz
  rw [pow_succ] at sz
  obtain ⟨_,l,r⟩:=birth_neighbors (show h<2^(5+b) by omega) (q:=den ((5+b)+1) (2*h+1)) rfl
  cases side <;> first | exact l | exact r

theorem edgeAt_iff {b h:ℕ} (win:inner b h) (side:Bool) (t:ℕ):
    edgeAt b h side t ↔ 0<signedDisp b h side ∧
      signedDisp b h side<gap (qden b h) (dden b h side) (2^level b) t := by
  let n:=level b
  let j:=anchor h
  let J:=2^t*j
  have tp:0<2^t:=Nat.two_pow_pos _
  have lo:13*2^(b+1+t)<J:=by
    rw [pow_add 2 (b+1) t,←Nat.mul_assoc,mul_comm _ (2^t)]
    exact Nat.mul_lt_mul_of_pos_left win.1 tp
  have hi:J<14*2^(b+1+t):=by
    rw [pow_add 2 (b+1) t,←Nat.mul_assoc,mul_comm _ (2^t)]
    exact Nat.mul_lt_mul_of_pos_left win.2 tp
  obtain ⟨v,l,r⟩:=values (i:=2*h) (inner_fit win) t
  change disp (n+t) J=disp n j at v
  change disp (n+t) (J-1)=disp n j+gap (qden b h) (dden b h false) (2^n) t at l
  change disp (n+t) (J+1)=disp n j-gap (qden b h) (dden b h true) (2^n) t at r
  have eq:n+t=5+(b+1+t):=by dsimp [n,level];omega
  cases side
  · change reversedEdge (n+t) (J-1) ↔ 0 < -disp n j ∧ -disp n j < _
    rw [eq,seed_edge_signs,←eq,show J-1+1=J by omega,l,v]
    have w:13*2^(b+1+t)≤J-1 ∧ J-1<14*2^(b+1+t):=by omega
    simp only [w,true_and]
    constructor <;> rintro ⟨a,c⟩ <;> constructor <;> linarith
  · change reversedEdge (n+t) J ↔ 0<disp n j ∧ disp n j < _
    rw [eq,seed_edge_signs,←eq,v,r]
    have w:13*2^(b+1+t)≤J ∧ J<14*2^(b+1+t):=⟨lo.le,hi⟩
    simp only [w,true_and,sub_neg]
    rfl

noncomputable def critical (b h:ℕ) (side:Bool) (win:inner b h):ℕ:=
  peak (qden b h) (dden b h side) (2^level b) (neighbor_bound win side) (Nat.two_pow_pos _)

theorem test_either {b h t:ℕ} (win:inner b h) (side:Bool) (hit:edgeAt b h side t):
    edgeAt b h side 0 ∨ edgeAt b h side (critical b h side win) := by
  obtain ⟨pos,g⟩:=(edgeAt_iff win side t).mp hit
  rcases peak_or_birth (q:=qden b h) (d:=dden b h side) (M:=2^level b) (positive ..) (positive ..)
      (Nat.two_pow_pos _) (neighbor_bound win side) t with a|a
  · exact Or.inl ((edgeAt_iff win side 0).mpr ⟨pos,g.trans_le a⟩)
  · exact Or.inr ((edgeAt_iff win side _).mpr ⟨pos,g.trans_le a⟩)

theorem index_birth {k i:ℕ} (lo:13*2^k < i) (hi:i < 14*2^k):
    ∃ b h t:ℕ, inner b h ∧ k=b+1+t ∧ i=2^t*anchor h := by
  induction k generalizing i with
  | zero=>norm_num at lo hi;omega
  | succ k ih=>
    rcases Nat.mod_two_eq_zero_or_one i with e|o
    · obtain ⟨j,rfl⟩:∃ j,i=2*j:=⟨i/2,by omega⟩
      rw [pow_succ] at lo hi
      obtain ⟨b,h,t,w,bk,ij⟩:=ih (i:=j) (by omega) (by omega)
      exact ⟨b,h,t+1,w,by omega,by rw [ij,pow_succ];ring⟩
    · let h:=i/2
      have e:i=2*h+1:=by dsimp [h];omega
      exact ⟨k,h,0,⟨e ▸ lo,e ▸ hi⟩,rfl,by simpa only [pow_zero,one_mul,anchor] using e⟩

#print axioms test_either
#print axioms index_birth
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

