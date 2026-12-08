import PeriodicProjectiveScale
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Filter
open scoped Topology

theorem support_bounds_at {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {z P : ℝ} (zp : 0 < z)
    (pp : 0 < P) (initial : Supports (ordinate f) z P) (hi : ordinate f z < 1) :
    ∃ c u : ℝ,0 < c ∧ ∀ p,Supports (ordinate f) z p → c ≤ p ∧ p ≤ u := by
  have right : ∃ r : ℝ,0 ≤ r ∧ ordinate f z < ordinate f r := by
    by_contra! none
    have zero : Supports (ordinate f) z 0:=by intro r rp;rw [zero_mul];linarith only [none r rp]
    exact (lt_irrefl 0) (Rotation.positive_support hf zp hi zero)
  obtain ⟨r,rp,gain⟩:=right
  have move : 0 < r-z:=pos_of_mul_pos_right (lt_of_lt_of_le (sub_pos.mpr gain) (initial r rp)) pp.le
  refine ⟨(ordinate f r-ordinate f z)/(r-z),(ordinate f z-ordinate f 0)/z,div_pos (sub_pos.mpr gain) move,?_⟩
  intro p line
  exact ⟨(div_le_iff₀ move).mpr (line r rp),(le_div_iff₀ zp).mpr (by linarith only [line 0 le_rfl])⟩

theorem same_ordinate_param {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {u v : ℝ}
    (up : 0 ≤ u) (vp : 0 ≤ v) (eq : ordinate f u=ordinate f v) (nd : Nondyadic (ordinate f v)) : u=v := by
  have conv (r : ℝ) (rp : 0 ≤ r) (nd_ : Nondyadic (ordinate f r)) :
      Tendsto (fun n=>point n (address (ordinate f r) n)) atTop (𝓝 (rayUnit r)) := by
    have dom:=rayUnit_mem rp
    have unit:=supported_ordinate_bounds hf rp nd_
    apply (mesh_limits (f:=f) (ix:=fun n=>address (ordinate f r) n) ?_).1
    intro n
    obtain ⟨fit,l,h⟩:=graph_interior hf ⟨dom.1,dom.2.le⟩ unit nd_ n
    obtain ⟨a,b⟩:=cell_address unit.1 n
    exact ⟨fit,l.le,h.le,a,b.le⟩
  have a:=conv u up (eq ▸ nd)
  rw [eq] at a
  have h:=tendsto_nhds_unique a (conv v vp nd)
  simpa only [projective_rayUnit up,projective_rayUnit vp] using congrArg projective h

theorem no_pure_periodic_support {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {z P : ℝ}
    (zp : 0 < z) (pp : 0 < P) (line : Supports (ordinate f) z P) (nd : Nondyadic (ordinate f z))
    {m : ℕ} (mp : 0 < m) (repeat_ : suffixValue (ordinate f z) m=ordinate f z) : False := by
  let y:=ordinate f z
  let s:=mesh m (address y m)
  let cell:=oddsBox s
  have un:=supported_ordinate_bounds hf zp.le nd
  have dom:=rayUnit_mem zp.le
  have fit:address y m < 2^m:=(graph_interior hf ⟨dom.1,dom.2.le⟩ un nd m).1
  have proper:=proper_mesh m (address y m) fit
  have bp:0 < cell.b:=Nat.sub_pos_of_lt proper.1
  have det:cell.b*cell.c=cell.a*cell.d+1:=odds_det proper (oriented m _ fit)
  have inherit (p : ℝ) (pos : 0 < p) (yes : Supports (ordinate f) z p) :
      ray cell z=z ∧ 0 < slope cell z ∧ Supports (ordinate f) z (slope cell z*p) := by
    obtain ⟨u,up,atRoot,kp,next,value⟩:=upper_support_suffix_exact hf zp pos yes nd m
    have eq:=same_ordinate_param hf up.le zp.le (value.trans repeat_) nd
    subst u
    exact ⟨atRoot,kp,next⟩
  obtain ⟨c,U,cp,bounds⟩:=support_bounds_at hf zp pp line un.2
  obtain ⟨fixed,kp,_⟩:=inherit P pp line
  have k:=bounded_scale_fixed pp kp cp line bounds (fun p pos yes=>(inherit p pos yes).2.2)
  have trace_:=(fixed_chart_trace zp.le bp det fixed)
  have wp:0 < weight cell z:=by unfold weight;positivity
  have eq:(weight cell z)^2=(cell.m:ℝ):=by
    change (cell.m:ℝ)/(weight cell z)^2=1 at k
    simpa only [one_mul] using ((div_eq_iff (sq_pos_of_pos wp).ne').mp k).symm
  have big:1 < cell.m:=show 1 < 2^m from one_lt_pow₀ (by decide) mp.ne'
  apply no_integral_trace_at_scale cell.m (cell.b+cell.c) big (w:=weight cell z) _ eq
  simpa only [Nat.cast_add] using trace_

#print axioms same_ordinate_param
#print axioms no_pure_periodic_support
end MinkowskiSeparation.MixedGrowth.Chords

