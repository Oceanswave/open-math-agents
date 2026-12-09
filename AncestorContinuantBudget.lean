import HistoricalReversalPacket
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan

/-- Pair of current spatial lengths obtained from the positive lengths at an ancestor. -/
def forwardPair : List Bool → ℝ → ℝ → ℝ × ℝ
  | [],x,y => (x,y)
  | a::w,x,y =>
    let v:=forwardPair w x y
    if a then (v.1+v.2,v.2) else (v.1,v.1+v.2)

/-- Denominator weights, reading the recent branch first. -/
def backWeights : List Bool → ℕ → ℕ → ℕ × ℕ
  | [],A,B => (A,B)
  | true::w,A,B => backWeights w A (A+B)
  | false::w,A,B => backWeights w (A+B) B

private theorem positive_pair (w:List Bool) {x y:ℝ} (xp:0<x) (yp:0<y) :
    0<(forwardPair w x y).1 ∧ 0<(forwardPair w x y).2 := by
  induction w with
  | nil=>exact ⟨xp,yp⟩
  | cons a w ih=>cases a <;> simp only [forwardPair, Bool.false_eq_true,if_false,if_true]
                  <;> constructor <;> linarith only [ih.1,ih.2]

private theorem terminal_budget {A B:ℕ} {c z M width:ℝ} {L R:AncestorVector}
    (cp:0<c) (mp:0≤M) (ap:0<A) (bp:0<B)
    (unit:(A:ℝ)*L.u+(B:ℝ)*R.u=1) (left:0<L.u)
    (rh:R.h=A) (lj:L.j<0) (rj:0≤R.j) (gap:R.j-L.j=width)
    (good:R.good c z M) :
    c*(B:ℝ)^2 + (A:ℝ)*B < z+width*M := by
  have right:=good.1
  have Apos:0<(A:ℝ):=by exact_mod_cast ap
  have Bpos:0<(B:ℝ):=by exact_mod_cast bp
  have low:0<(B:ℝ)*R.u:=mul_pos Bpos right
  have high:(B:ℝ)*R.u<1:=by linarith only [unit,mul_pos Apos left]
  have sq:((B:ℝ)*R.u)^2 < 1:=by nlinarith only [mul_pos (sub_pos.mpr high) (show 0<1+(B:ℝ)*R.u by linarith only [low])]
  have cut:=good.2.2 rj
  rw [rh] at cut
  have small:(c*(B:ℝ)^2+(A:ℝ)*B)*R.u^2 < (z+R.j*M)*R.u^2:=by
    nlinarith only [mul_lt_mul_of_pos_left sq cp,mul_lt_mul_of_pos_left high (mul_pos Apos right),cut]
  have get:=lt_of_mul_lt_mul_right small (sq_nonneg R.u)
  exact get.trans_le (by gcongr; linarith only [gap,lj])

private theorem walk_budget (w:List Bool) {x y c z M:ℝ} (xp:0<x) (yp:0<y)
    (cp:0<c) (mp:0≤M) (age:ℕ) (L R:AncestorVector) (A B:ℕ) (ap:0<A) (bp:0<B)
    (pair:(L.u,R.u)=forwardPair w x y)
    (unit:(A:ℝ)*L.u+(B:ℝ)*R.u=1) (lh:L.h= -(B:ℝ)) (rh:R.h=A)
    (lj:L.j<0) (rj:0≤R.j) (gap:R.j-L.j=(2:ℝ)^age)
    (H:fullHistory c z M w.length age L R) :
    let p:=backWeights w A B
    c*(p.2:ℝ)^2+(p.1:ℝ)*p.2 < z+2^(age+w.length)*M := by
  induction w generalizing age L R A B with
  | nil=>
    simpa only [backWeights,List.length_nil,Nat.add_zero] using
      terminal_budget cp mp ap bp unit H.1.1 rh lj rj gap H.2.1
  | cons a w ih=>
    obtain ⟨X,Y⟩:=positive_pair w xp yp
    have p:=congrArg Prod.fst pair
    have q:=congrArg Prod.snd pair
    change L.u=(forwardPair (a::w) x y).1 at p
    change R.u=(forwardPair (a::w) x y).2 at q
    have S:age+(a::w).length=age+1+w.length:=by simp;omega
    rw [S]
    change fullHistory c z M (w.length+1) age L R at H
    obtain hl|hr:=H.2.2.2
    · obtain ⟨G,_,_⟩:=history_heads hl
      have P:0<L.u-R.u:=G.1
      cases a
      · simp only [forwardPair,Bool.false_eq_true,if_false] at p q
        linarith only [p,q,P,Y]
      · simp only [forwardPair,if_true] at p q
        apply ih (age+1) (L.older R) R A (A+B) ap (by omega) _ _ _ rh _ rj _ hl
        · apply Prod.ext <;> dsimp [AncestorVector.older] <;> linarith only [p,q]
        · dsimp [AncestorVector.older];push_cast;linear_combination unit
        · dsimp [AncestorVector.older];push_cast;linarith only [lh,rh]
        · dsimp [AncestorVector.older];linarith only [lj,rj]
        · dsimp [AncestorVector.older];rw [pow_succ];linarith only [gap]
    · obtain ⟨_,G,_⟩:=history_heads hr
      have P:0<R.u-L.u:=G.1
      cases a
      · simp only [forwardPair,Bool.false_eq_true,if_false] at p q
        apply ih (age+1) L (R.older L) (A+B) B (by omega) bp _ _ lh _ lj _ _ hr
        · apply Prod.ext <;> dsimp [AncestorVector.older] <;> linarith only [p,q]
        · dsimp [AncestorVector.older];push_cast;linear_combination unit
        · dsimp [AncestorVector.older];push_cast;linarith only [lh,rh]
        · dsimp [AncestorVector.older];linarith only [lj,rj]
        · dsimp [AncestorVector.older];rw [pow_succ];linarith only [gap]
      · simp only [forwardPair,if_true] at p q
        linarith only [p,q,P,X]

theorem HistoryPacket.continuant_budget {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s)
    (w:List Bool) (room:w.length≤b) {x y:ℝ} (xp:0<x) (yp:0<y)
    (pair:(1-θ b h s,θ b h s)=forwardPair w x y) :
    let p:=backWeights w 1 1
    49*(p.2:ℝ)^2+400*(p.1:ℝ)*p.2 < 50+504*2^(w.length+1) := by
  have H:=D.history fl w.length room
  let L:AncestorVector:=⟨1-θ b h s,-1,-1⟩
  let R:AncestorVector:=⟨θ b h s,1,1⟩
  have G:fullHistory (49/400) (z b h s) (mass b h) w.length 1 L R:=by
    simpa [L,R,SymbolicAncestor.eval,sub_eq_add_neg] using H
  have T:=walk_budget w xp yp (c:=49/400) (by norm_num)
    (M:=mass b h) (by linarith only [D.packet.box.massLow]) 1 L R 1 1
    (by decide) (by decide) pair (by dsimp [L,R];ring) (by norm_num [L]) (by norm_num [R])
    (by norm_num [L]) (by norm_num [R]) (by norm_num [L,R]) G
  dsimp only at T ⊢
  rw [Nat.add_comm 1] at T
  have P:0<(2:ℝ)^(w.length+1):=by positivity
  nlinarith only [T,D.packet.box.dispHigh,mul_lt_mul_of_pos_left D.packet.box.massHigh P]

#print axioms HistoryPacket.continuant_budget
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
