import UniqueProjectiveSupport
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem positive_max_for_slope {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {P v : ℝ}
    (pp : 0 < P) (vp : 0 ≤ v) (gain : P*v < ordinate f v) :
    ∃ z : ℝ,0 < z ∧ Supports (ordinate f) z P := by
  let R:=max v (1/P)
  have rp : 0 ≤ R:=vp.trans (le_max_left ..)
  have cont : ContinuousOn (ordinate f) (Icc 0 R):=by
    change ContinuousOn (f ∘ rayUnit) (Icc 0 R)
    apply hf.1.comp
    · apply continuousOn_id.div (continuousOn_const.add continuousOn_id)
      intro z hz;change 1+z≠0; linarith only [hz.1]
    · intro z hz
      have h:=rayUnit_mem hz.1
      exact ⟨h.1,h.2.le⟩
  have cont_ : ContinuousOn (fun t=>ordinate f t-P*t) (Icc 0 R):=
    cont.sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨z,dom,peak⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr rp) cont_
  have atV : ordinate f v-P*v ≤ ordinate f z-P*z:=peak ⟨vp,le_max_left ..⟩
  have pos : 0 < ordinate f z-P*z:=by linarith only [atV,gain]
  have zp : 0 < z:=dom.1.lt_of_ne (by
    intro eq;rw [←eq,(ordinate_values hf).1,mul_zero,sub_zero] at pos;exact pos.false)
  refine ⟨z,zp,?_⟩
  intro w wp
  by_cases fit:w ≤ R
  · have h : ordinate f w-P*w ≤ ordinate f z-P*z:=peak ⟨wp,fit⟩
    linarith only [h]
  · have far : 1/P < w:=(le_max_right _ _).trans_lt (lt_of_not_ge fit)
    have cost : 1 < w*P:=(div_lt_iff₀ pp).mp far
    have domw:=rayUnit_mem wp
    have hi:=Orbit.increasing hf (show rayUnit w∈Icc (0:ℝ) 1 from ⟨domw.1,domw.2.le⟩)
      (show (1:ℝ)∈Icc (0:ℝ) 1 by simp) domw.2.le
    rw [hf.2.2.1] at hi
    change ordinate f w ≤ 1 at hi
    linarith only [cost,hi,pos]

theorem contact_interval {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {P : ℝ} (pp : 0 < P)
    (small : P < 7/12) : ∃ z : ℝ,0 < z ∧ Supports (ordinate f) z P := by
  apply positive_max_for_slope hf pp (show 0 ≤ (3/4:ℝ) by norm_num)
  have pos:= (mesh_value hf (by decide : 7 ≤ 2^4)).2
  have eq:point 4 7=(3/4:ℝ)/(1+3/4):=by norm_num [point,vertex,add]
  rw [eq] at pos
  change P*(3/4) < f ((3/4)/(1+3/4))
  rw [pos];norm_num at *;linarith only [small]

theorem interval_into_supported_ordinates {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) :
    ∃ Y : Ioo (0:ℝ) (7/12) → ℝ, Function.Injective Y ∧
      ∀ p, Irrational (Y p) ∧ ∃ z : ℝ,0 < z ∧ Supports (ordinate f) z (p:ℝ) ∧ ordinate f z=Y p := by
  choose z zp line using (fun p : Ioo (0:ℝ) (7/12)=>contact_interval hf p.property.1 p.property.2)
  refine ⟨fun p=>ordinate f (z p),?_,fun p=>⟨irrational_at_support hf (zp p) p.property.1 (line p),
    z p,zp p,line p,rfl⟩⟩
  intro p q same
  have eq:=same_ordinate_param hf (zp p).le (zp q).le same
    (nondyadic_at_support hf (zp q) q.property.1 (line q))
  apply Subtype.ext
  exact projective_support_unique hf (zp q) p.property.1 q.property.1 (eq ▸ line p) (line q)

#print axioms positive_max_for_slope
#print axioms interval_into_supported_ordinates
end MinkowskiSeparation.MixedGrowth.Chords

