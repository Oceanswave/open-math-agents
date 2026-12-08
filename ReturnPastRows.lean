import FixedReturnEigencones
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.Swaps.Distortion Set
open scoped NNReal
noncomputable section

def transposeLoop (w:Word):Word:={w with b:=w.c,c:=w.b}
theorem transpose_floor {n:ℕ} {w:Word} (h:Floor n w):Floor n (transposeLoop w):=
  ⟨h.1,h.2.2.1,h.2.1,h.2.2.2⟩
theorem transpose_det (w:Word):determinant (transposeLoop w)=determinant w:=by
  dsimp [transposeLoop,determinant];ring
theorem transpose_apply (l:V) (w:Word):applyWord (transposeLoop w) l=rowWord l w:=by
  apply Prod.ext <;> dsimp [applyWord,rowWord,transposeLoop] <;>ring

theorem common_row_context {w:Word} {j:ℕ} (low:Floor (2^j) w) (det:determinant w=1) {e l:V}
    (ep:0<e.1) (lp:0<l.1):cone (distortion j) (rowWord e w) (rowWord l w):=by
  rw [←transpose_apply,←transpose_apply]
  exact common_prefix (transpose_floor low) ((transpose_det w).trans det) lp ep

def rowSlope (l:V):ℝ:=(l.2:ℝ)/(l.1:ℝ)
theorem row_nonneg (l:V):0 ≤ rowSlope l:=by dsimp[rowSlope];positivity
theorem row_head_pos {l:V} {w:Word} (lp:0<l.1) (wp:0<w.a):0<(rowWord l w).1:=
  add_pos_of_pos_of_nonneg (mul_pos lp (by exact_mod_cast wp)) zero_le

theorem row_projects {l:V} (lp:0<l.1) {w:Word} (wp:0<w.a):
    projects (transposeLoop w) (rowSlope (rowWord l w)) (rowSlope l):=by
  have pos:(l.1:ℝ)≠0:=by exact_mod_cast lp.ne'
  have wh:0<((rowWord l w).1:ℝ):=by exact_mod_cast row_head_pos lp wp
  have den:(l.1:ℝ)*w.a+l.2*w.b≠0:=wh.ne'
  dsimp [projects,transposeLoop,rowSlope,rowWord]
  push_cast
  field_simp [pos,den]

theorem project_preserves {w:Word} (fl:Floor 1 w) (dt:determinant w=1) (e:LoopEigen w)
    {x y l h:ℝ} (ep:e.ray∈Icc l h) (yp:y∈Icc l h) (nn:0≤y) (xy:projects w x y):x∈Icc l h:=by
  obtain ⟨s,bounds,eq⟩:=project_step fl dt e nn xy
  have rp:0≤1-s:=by linarith only [bounds.2]
  rw [eq]
  exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left ep.1 rp,mul_le_mul_of_nonneg_left yp.1 bounds.1],
    by nlinarith only [mul_le_mul_of_nonneg_left ep.2 rp,mul_le_mul_of_nonneg_left yp.2 bounds.1]⟩

def loopProduct : List Word→Word
  | []=>Jump.unit
  | w::ws=>w.merge (loopProduct ws)

theorem row_merge (l:V) (A B:Word):rowWord l (A.merge B)=rowWord (rowWord l A) B:=by
  apply Prod.ext <;> dsimp [rowWord,Word.merge] <;> push_cast <;> ring

theorem tiled_row_preserved {U D:Word} (uF:Floor 1 U) (dF:Floor 1 D) (uD:determinant U=1) (dD:determinant D=1)
    (u:LoopEigen (transposeLoop U)) (d:LoopEigen (transposeLoop D))
    (ws:List Word) (tags:∀w∈ws,w=U ∨ w=D) (e:V) (ep:0<e.1)
    (start:rowSlope e∈Icc (min u.ray d.ray) (max u.ray d.ray)):
    rowSlope (rowWord e (loopProduct ws))∈Icc (min u.ray d.ray) (max u.ray d.ray):=by
  induction ws generalizing e with
  | nil=>simpa [loopProduct,rowWord,Jump.unit] using start
  | cons w ws ih=>
    rw [loopProduct,row_merge]
    have more:=ih (fun v h=>tags v (List.mem_cons_of_mem _ h))
    rcases tags w List.mem_cons_self with rfl|rfl
    · exact more _ (row_head_pos ep uF.1) (project_preserves (transpose_floor uF) ((transpose_det _).trans uD) u
        ⟨min_le_left ..,le_max_left ..⟩ start (row_nonneg _) (row_projects ep uF.1))
    · exact more _ (row_head_pos ep dF.1) (project_preserves (transpose_floor dF) ((transpose_det _).trans dD) d
        ⟨min_le_right ..,le_max_right ..⟩ start (row_nonneg _) (row_projects ep dF.1))

#print axioms common_row_context
#print axioms tiled_row_preserved
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

