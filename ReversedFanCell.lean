import CriticalFanIndex
open private MinkowskiSeparation.Bisection.FiniteFan.mirror MinkowskiSeparation.Bisection.FiniteFan.flip_left from FiniteFanCutoff
open private MinkowskiSeparation.Bisection.FanDecision.frame_zero from TenBranchEquivalence
open private MinkowskiSeparation.Bisection.FanDecision.fan_move from TenFanBranches
namespace MinkowskiSeparation.Bisection.FanDecision
open MinkowskiSeparation.Bisection MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth Set

def inward (n:ℕ):ℕ→Box
  | 0=>siblingBox n
  | i+1=>if midpoint (registers n) ≤ 0 then (inward n i).left else (inward n i).right

private theorem to_frame (n i:ℕ):
    (if midpoint (registers n) ≤ 0 then MinkowskiSeparation.Bisection.FiniteFan.mirror (encode (inward n i)) else encode (inward n i))=frame (registers n) i:=by
  induction i with
  | zero=>rw [MinkowskiSeparation.Bisection.FanDecision.frame_zero,inward,encode_sibling]
  | succ i ih=>
    have eq:frame (registers n) (i+1)=right (frame (registers n) i):=MinkowskiSeparation.Bisection.FanDecision.fan_move .. 
    rw [eq,inward]
    by_cases side:midpoint (registers n) ≤ 0
    · simp only [if_pos side,encode_left,MinkowskiSeparation.Bisection.FiniteFan.flip_left] at *
      rw [ih]
    · simp only [if_neg side,encode_right] at *
      rw [ih]

theorem inward_shape (n i:ℕ):let v:=inward n i;let h:=16+n+1+i
    v=mesh h v.j ∧ v.j < 2^h ∧ cell h v.j ⊆ discarded n:=by
  induction i with
  | zero=>
    obtain ⟨eq,sz⟩:=sibling_shape n
    have idx:(siblingBox n).j=sibling n:=by by_cases h:takeLeft (path n) <;> simp [siblingBox,sibling,h,Box.left,Box.right]
    simpa only [inward,Nat.add_zero,idx,discarded] using (And.intro eq (And.intro sz (Set.Subset.rfl : cell (16+n+1) (sibling n) ⊆ _)))
  | succ i ih=>
    let v:=inward n i
    let h:=16+n+1+i
    obtain ⟨sh,sz,sub⟩:=ih
    change v=mesh h v.j at sh
    change v.j < 2^h at sz
    change cell h v.j ⊆ _ at sub
    dsimp only
    by_cases dir:midpoint (registers n) ≤ 0
    · simp only [inward,if_pos dir]
      change v.left=mesh (h+1) (2*v.j) ∧ 2*v.j < 2^(h+1) ∧ cell (h+1) (2*v.j) ⊆ _
      rw [mesh_left,←sh,pow_succ]
      exact ⟨rfl,by omega,fun _ u=>sub (children h v.j ▸ Or.inl u)⟩
    · simp only [inward,if_neg dir]
      change v.right=mesh (h+1) (2*v.j+1) ∧ 2*v.j+1 < 2^(h+1) ∧ cell (h+1) (2*v.j+1) ⊆ _
      rw [mesh_right,←sh,pow_succ]
      exact ⟨rfl,by omega,fun _ u=>sub (children h v.j ▸ Or.inr u)⟩

theorem reversed_at_hit (n i:ℕ) (hit:hitAt 1 (outerDen (registers n)) ((registers n).1+(registers n).2.1)
    (margin (registers n)) |midpoint (registers n)| i):
    ∃ h j:ℕ,j < 2^h ∧ cell h j ⊆ cell 16 27549 ∧
      (encode (mesh h j)).2.2.1 ≤ 0 ∧ (encode (mesh h j)).2.2.2 ≤ 0:=by
  let s:=registers n
  have l:(frame s i).2.2.1 ≤ 0:=by
    change outerDen s+i*(s.1+s.2.1)+2^i*((i:ℤ)*|midpoint s|-margin s) ≤ 0
    change outerDen s+i*(s.1+s.2.1) ≤ 1*2^i*(margin s-(i:ℤ)*|midpoint s|) at hit
    nlinarith only [hit]
  have r:(frame s i).2.2.2 ≤ 0:=by
    change -(2:ℤ)^i*|midpoint s| ≤ 0
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (abs_nonneg _)
  have eq:=to_frame n i
  obtain ⟨sh,sz,sub⟩:=inward_shape n i
  refine ⟨16+n+1+i,(inward n i).j,sz,sub.trans (discarded_seed n),?_⟩
  rw [←sh]
  change (frame (registers n) i).2.2.1 ≤ 0 at l
  change (frame (registers n) i).2.2.2 ≤ 0 at r
  rw [←eq] at l r
  by_cases side:midpoint (registers n) ≤ 0
  · simp only [if_pos side,MinkowskiSeparation.Bisection.FiniteFan.mirror] at l r
    exact ⟨r,l⟩
  · simp only [if_neg side] at l r
    exact ⟨l,r⟩

#print axioms reversed_at_hit
end MinkowskiSeparation.Bisection.FanDecision


