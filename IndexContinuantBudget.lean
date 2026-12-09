import AncestorContinuantBudget
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh

def recentBits : ℕ → ℤ → List Bool
  | 0,_ => []
  | n+1,i => (i%2==1)::recentBits n (i/2)
@[simp] theorem recentBits_length (n:ℕ) (i:ℤ) : (recentBits n i).length=n := by
  induction n generalizing i <;> simp [recentBits, *]

noncomputable def denPair (d i:ℕ) (s:Bool) : ℝ×ℝ :=
  if s then ((den d i:ℝ),(den d (i+1):ℝ)) else ((den d (i+1):ℝ),(den d i:ℝ))

private theorem pair_child (d j:ℕ) (s a:Bool) :
    let v:=denPair d j s
    denPair (d+1) (2*j+(if a then 1 else 0)) s=
      if (if s then a else !a) then (v.1+v.2,v.2) else (v.1,v.1+v.2) := by
  have ev (i:ℕ):den (d+1) (2*i)=den d i:=by simp [den,even_vertex]
  have md (i:ℕ):den (d+1) (2*i+1)=den d i+den d (i+1):=by simp [den,odd_vertex,add]
  have en:den (d+1) (2*j+1+1)=den d (j+1):=by rw [show 2*j+1+1=2*(j+1) by omega,ev]
  cases s <;> cases a <;> simp [denPair,ev,md,en] <;> ac_rfl

private theorem pair_word (n d:ℕ) (room:n≤d) (i:ℕ) (s:Bool) :
    ∃x y:ℝ,0<x ∧ 0<y ∧ denPair d i s=forwardPair (recentBits n (rowCode i s)) x y := by
  induction n generalizing d i with
  | zero=>
    refine ⟨(denPair d i s).1,(denPair d i s).2,?_,?_,rfl⟩
    all_goals cases s <;> dsimp [denPair] <;> exact_mod_cast positive _ _
  | succ n ih=>
    obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
    let j:=i/2
    let a:=i%2==1
    let bit:=if s then a else !a
    have idx:2*j+(if a then 1 else 0)=i:=by dsimp [a,j];split <;> simp_all <;> omega
    have par:=pair_child d j s a
    have code:rowCode i s=2*rowCode j s+(if bit then (1:ℤ) else 0):=by
      have H:=(row_children d j s a).2
      rwa [idx] at H
    have tail:rowCode i s/2=rowCode j s:=by rw [code];split <;> omega
    have first:(rowCode i s%2==1)=bit:=by rw [code];cases bit <;> simp
    obtain ⟨x,y,X,Y,E⟩:=ih d (by omega) j
    refine ⟨x,y,X,Y,?_⟩
    rw [idx] at par
    change denPair (d+1) i s = if bit then (_,_) else (_,_) at par
    simpa only [recentBits,first,tail,forwardPair,←E] using par

private theorem pair_scale (w:List Bool) (x y t:ℝ) :
    forwardPair w (x*t) (y*t) = ((forwardPair w x y).1*t,(forwardPair w x y).2*t) := by
  induction w with
  | nil=>rfl
  | cons a w ih=>cases a <;> simp [forwardPair,ih,add_mul]

theorem HistoryPacket.index_budget {b h:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s)
    (n:ℕ) (room:n≤b) :
    let p:=backWeights (recentBits n (rowCode h s)) 1 1
    49*p.2^2+400*p.1*p.2 < 50+504*2^(n+1) := by
  let w:=recentBits n (rowCode h s)
  have len:w.length=n:=recentBits_length n _
  obtain ⟨x,y,X,Y,E⟩:=pair_word n (5+b) (by omega) h s
  let T:ℝ:=(den (5+b) h:ℝ)+(den (5+b) (h+1):ℝ)
  have Tpos:0<T:=add_pos (by exact_mod_cast positive _ _) (by exact_mod_cast positive _ _)
  have pair:(1-θ b h s,θ b h s)=forwardPair w (x*T⁻¹) (y*T⁻¹) := by
    rw [pair_scale,show forwardPair w x y=denPair (5+b) h s from E.symm,angle_eq_rowAngle]
    cases s <;> dsimp [denPair,rowAngle] <;> apply Prod.ext <;> dsimp <;>
      change _ = _*T⁻¹ <;> simp only [div_eq_mul_inv] <;>
      first | rfl | (dsimp [T] at Tpos ⊢;field_simp [Tpos.ne'];ring)
  have G:=D.continuant_budget fl w (by omega) (mul_pos X (inv_pos.mpr Tpos)) (mul_pos Y (inv_pos.mpr Tpos)) pair
  dsimp only at G ⊢
  rw [len] at G
  exact_mod_cast G

#print axioms HistoryPacket.index_budget
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
