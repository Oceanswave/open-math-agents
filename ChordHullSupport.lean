import QuestionGraphMeshLimits
import ContactTangentSlopes
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Filter Set
open scoped Topology

theorem projective_strict {u v : ℝ} (ord : u < v) (v1 : v < 1) : projective u < projective v := by
  apply (div_lt_div_iff₀ (sub_pos.mpr (ord.trans v1)) (sub_pos.mpr v1)).mpr
  linarith only [ord]

theorem uncut_chord {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} {jx : ℕ → ℕ}
    (central : bracketsGraph f x jx) (clear_ : ∀ n l k : ℕ, ¬above n l (jx n) k)
    {u v : ℝ} (u0 : 0 ≤ u) (ux : u < x) (xv : x < v) (v1 : v < 1) :
    (f v-f x)/(projective v-projective x) ≤ (f x-f u)/(projective x-projective u) := by
  obtain ⟨il,bl⟩:=graph_bracket_exists hf ⟨u0,(ux.trans (xv.trans v1)).le⟩
  obtain ⟨ir,br⟩:=graph_bracket_exists hf ⟨(u0.trans ux.le).trans xv.le,v1.le⟩
  obtain ⟨pl,yl⟩:=mesh_limits bl
  obtain ⟨pj,yj⟩:=mesh_limits central
  obtain ⟨pr,yr⟩:=mesh_limits br
  have rl:=projective_limit pl (ux.trans (xv.trans v1))
  have rj:=projective_limit pj (xv.trans v1)
  have rr:=projective_limit pr v1
  have ul:=projective_strict ux (xv.trans v1)
  have ur:=projective_strict xv v1
  rw [div_le_div_iff₀ (sub_pos.mpr ur) (sub_pos.mpr ul)]
  by_contra! fail
  have hi:(f x+0-f u)*(projective v-projective u) <
      (f v-f u)*(projective x-projective u):=by linarith only [fail]
  have A:=((yj.add mesh_step_zero).sub yl).mul (rr.sub rl)
  have B:=(yr.sub yl).mul (rj.sub rl)
  have visited:=A.eventually_lt B hi
  have lp:=pl.eventually_lt pj ux
  have rp:=pj.eventually_lt pr xv
  have left_:=rl.eventually_lt rj ul
  have right_:=rj.eventually_lt rr ur
  obtain ⟨n,h⟩:=(visited.and (lp.and (rp.and (left_.and right_)))).exists
  have L:il n < jx n:=by
    by_contra! rev
    exact not_le_of_gt h.2.1 (point_order rev (bl n).1.le)
  have R:jx n < ir n:=by
    by_contra! rev
    exact not_le_of_gt h.2.2.1 (point_order rev (central n).1.le)
  exact clear_ n _ _ (certificate_of_chord L R (br n).1 h.2.2.2.1 h.2.2.2.2 h.1)

noncomputable def rayUnit (v : ℝ) : ℝ := v/(1+v)
theorem rayUnit_mem {v : ℝ} (p : 0 ≤ v) : rayUnit v ∈ Ico (0:ℝ) 1 := by
  have d:0 < 1+v:=by linarith only [p]
  exact ⟨div_nonneg p d.le,(div_lt_one d).mpr (by linarith)⟩
theorem rayUnit_inc {u v : ℝ} (up : 0 ≤ u) (lt : u < v) : rayUnit u < rayUnit v := by
  apply (div_lt_div_iff₀ (by linarith only [up]) (by linarith only [up,lt])).mpr
  linarith only [lt]
theorem projective_rayUnit {v : ℝ} (p : 0 ≤ v) : projective (rayUnit v)=v := by
  have nz:1-rayUnit v≠0:=(sub_pos.mpr (rayUnit_mem p).2).ne'
  apply (div_eq_iff nz).mpr
  unfold rayUnit
  field_simp [show (1:ℝ)+v≠0 by linarith only [p]]
  <;> ring

theorem line_from_clear {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {z : ℝ} (zp : 0 < z) {j : ℕ → ℕ} (central : bracketsGraph f (rayUnit z) j)
    (clear_ : ∀ n l k : ℕ, ¬above n l (j n) k) :
    ∃ slope : ℝ, Supports (ordinate f) z slope := by
  apply supporting_line_of_chords zp
  intro u v up uz zv
  have vp:0 ≤ v:=(zp.trans zv).le
  have h:=uncut_chord hf central clear_ (rayUnit_mem up).1 (rayUnit_inc up uz) (rayUnit_inc zp.le zv) (rayUnit_mem vp).2
  rw [projective_rayUnit up,projective_rayUnit zp.le,projective_rayUnit vp] at h
  exact h

#print axioms uncut_chord
#print axioms line_from_clear
end MinkowskiSeparation.MixedGrowth.Chords

