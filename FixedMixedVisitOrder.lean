import ReturnVisitTiles
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.Swaps.Distortion Set
open MinkowskiLocalSlopes.Mesh Swap OMA.S_oeis_a048820
noncomputable section

theorem fixed_mixed_visit_order {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Ico (0:ℝ) 1)
    (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x):
    ∃N:ℕ,∀{T m n τ:ℕ} {A:ℕ→ℕ} {upper:ℕ→Bool} {U D:Word} {α:ℝ},
    ReturnTiles (fun j=>bit x (T+j)) A upper m n U D → StrictMono A →
    6  <  m+n → 1 ≤ 6*α → 6*α ≤ 5 → shortCounts α (zeroPrefix (fun j=>bit x (T+j))) (m+n) →
    JointTrace U D τ (m+n) → determinant U=1 → determinant D=1 → 4 ≤ trace U → 4 ≤ trace D →
    ∀i,T+A i ≥ N → A 0+6*(m+n+3) ≤ A i → upper i ≠ upper (i+1) →
    if τ^2 < 2^(m+n) then suffixValue x (T+A (i+2)) ≤ suffixValue x (T+A i)
    else suffixValue x (T+A i) ≤ suffixValue x (T+A (i+2)):=by
  obtain ⟨N,order⟩:=eventual_return_order hf unit fx nd peak
  refine ⟨N,?_⟩
  intro T m n τ A upper U D α tiles inc long lo hi legal joint ud dd u4 d4 i late size mix
  obtain ⟨u⟩:=loop_eigen_exists ud u4
  obtain ⟨d⟩:=loop_eigen_exists dd d4
  have ut:trace (transposeLoop U)=trace U:=rfl
  have dt:trace (transposeLoop D)=trace D:=rfl
  obtain ⟨v⟩:=loop_eigen_exists ((transpose_det _).trans ud) (ut ▸ u4)
  obtain ⟨w⟩:=loop_eigen_exists ((transpose_det _).trans dd) (dt ▸ d4)
  have uf:=positive_of_trace ud (show 3 ≤ trace U by omega)
  have df:=positive_of_trace dd (show 3 ≤ trace D by omega)
  let L:=m+n
  let s:=cellAt x (T+A i)
  let t:=cellAt x (T+A (i+2))
  obtain ⟨time,mat⟩:=tiles.mixed i mix
  rw [digits_shift] at mat
  have clock:T+A (i+2)=T+A i+L:=by dsimp[L];omega
  have fit:((if upper i then U.merge D else D.merge U).act s)=t:=by
    dsimp [s,t];rw [←mat,clock];exact matrix_fits unit.1 _ _
  have all_:=visit_future hf unit fx nd tiles inc uf df ud dd u d
  obtain ⟨e,head,past,co⟩:=visit_past unit.1 tiles inc uf df ud dd v w long lo hi legal i size
  have sb:0 < s.b:=positive _ _
  let gain:=fun z=>weight t z/weight s z
  have sign (z:ℝ) (fz:z∈Icc (min u.ray d.ray) (max u.ray d.ray)):
      (τ^2 < 2^L ∧ (gain z)^2 < (2:ℝ)^L) ∨ (2^L+9 ≤ τ^2 ∧ (2:ℝ)^L < (gain z)^2):=by
    cases tag:upper i with
    | false=>
      simp [tag] at fit
      have p:rowSlope e∈Icc (min w.ray v.ray) (max w.ray v.ray):=by simpa only [min_comm w.ray,max_comm w.ray] using past
      have z':z∈Icc (min d.ray u.ray) (max d.ray u.ray):=by simpa only [min_comm d.ray,max_comm d.ray] using fz
      have h:=distorted_loop_secant joint.swap (le_refl (L+2)) dd ud d u w v head p sb co z'
      dsimp only at h;rw [fit] at h;exact h
    | true=>
      simp [tag] at fit
      have h:=distorted_loop_secant joint (le_refl (L+2)) ud dd u d v w head past sb co fz
      dsimp only at h;rw [fit] at h;exact h
  have start:=sign _ (all_ i)
  have finish:=sign _ (all_ (i+2))
  have o:=order (T+A i) late L
  rw [←clock] at o
  change ((2:ℝ)^L < (gain (param s x))^2 → (2:ℝ)^L < (gain (param t x))^2 → _) ∧
    ((gain (param s x))^2 < (2:ℝ)^L → (gain (param t x))^2 < (2:ℝ)^L → _) at o
  split
  · next below=>
      change τ^2 < 2^L at below
      exact o.2 (start.resolve_right (fun h=>by omega)).2 (finish.resolve_right (fun h=>by omega)).2
  · next above=>
      change ¬τ^2 < 2^L at above
      exact o.1 (start.resolve_left (fun h=>above h.1)).2 (finish.resolve_left (fun h=>above h.1)).2

#print axioms fixed_mixed_visit_order
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

