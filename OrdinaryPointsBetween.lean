import ExceptionalAllOrders
open private MinkowskiLocalSlopes.Mesh.Orbit.between MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs from OrbitBracket
open private MinkowskiSeparation.Bisection.seed_open from FixedPointTangencies
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Bisection

theorem upward_normal {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (lo:0 ≤ a) (ab:a < b) (high:b ≤ 1/2) (fa:f a < a) (fb:b < f b):
    ∃ z∈Ioo a b,f z=z ∧ ExponentAtMostTwo z:=by
  let K:={z:ℝ | z∈Icc a b ∧ f z=z}
  have unit:Icc a b⊆Icc (0:ℝ) 1:=fun z h=>⟨lo.trans h.1,by linarith [h.2]⟩
  have closed:IsClosed K:=(isClosed_Icc : IsClosed (Icc a b)).isClosed_eq (hf.1.mono unit) continuousOn_id
  have compact:IsCompact K:=isCompact_Icc.of_isClosed_subset closed (fun _ h=>h.1 : K⊆Icc a b)
  obtain ⟨z,hz,fz⟩:=MinkowskiLocalSlopes.Mesh.Orbit.between hf lo (by linarith) ab.le fa.le fb.le
  obtain ⟨l,hl,least⟩:=compact.exists_isLeast (show K.Nonempty from ⟨z,hz,fz⟩)
  obtain ⟨mem,fl⟩:=hl
  have al:a < l:=lt_of_le_of_ne mem.1 (by rintro rfl;linarith)
  have lb:l < b:=lt_of_le_of_ne mem.2 (by rintro rfl;linarith)
  refine ⟨l,⟨al,lb⟩,fl,exponent_left hf ⟨lo.trans_lt al,lb.trans_le high⟩ fl al ?_⟩
  intro v av vl
  by_contra! above
  obtain ⟨w,hw,fw⟩:=MinkowskiLocalSlopes.Mesh.Orbit.between hf lo (by linarith) av.le fa.le above.le
  have before:=least (show w∈K from ⟨⟨hw.1,hw.2.trans (vl.le.trans mem.2)⟩,fw⟩)
  exact (not_le_of_gt vl) (before.trans hw.2)

def Exceptional (f:ℝ→ℝ) (x:ℝ):Prop:=x∈Ioo (0:ℝ) (1/2) ∧ f x=x ∧ Liouville x
def OrdinaryLower (f:ℝ→ℝ) (x:ℝ):Prop:=x∈Ioo (5/12:ℝ) (3/7) ∧ f x=x ∧ ExponentAtMostTwo x

theorem ordinary_between_exceptional {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (ex:Exceptional f x) (ey:Exceptional f y) (lt:x < y):∃ z,OrdinaryLower f z ∧ x < z ∧ z < y:=by
  obtain ⟨hx,fx,lx⟩:=ex
  obtain ⟨hy,fy,ly⟩:=ey
  have X:=MinkowskiSeparation.Bisection.seed_open (lower_seed hf hx fx)
  have Y:=MinkowskiSeparation.Bisection.seed_open (lower_seed hf hy fy)
  obtain ⟨a,xa,ay,fa⟩:=(liouville_forces_inward hf hx fx (fun e=>excludes_liouville hx.1 e lx)).2 y lt
  obtain ⟨b,ab,by_,fb⟩:=(liouville_forces_inward hf hy fy (fun e=>excludes_liouville hy.1 e ly)).1 a ay
  obtain ⟨z,mem,fz,tz⟩:=upward_normal hf (hx.1.trans xa).le ab (by_.trans hy.2).le fa fb
  exact ⟨z,⟨⟨X.1.trans (xa.trans mem.1),(mem.2.trans by_).trans Y.2⟩,fz,tz⟩,xa.trans mem.1,mem.2.trans by_⟩

theorem ordinary_before_after {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (e:Exceptional f x):
    (∃ u,OrdinaryLower f u ∧ u < x) ∧ (∃ v,OrdinaryLower f v ∧ x < v):=by
  obtain ⟨hx,fx,lx⟩:=e
  have W:=MinkowskiSeparation.Bisection.seed_open (lower_seed hf hx fx)
  obtain ⟨L,R⟩:=liouville_forces_inward hf hx fx (fun e=>excludes_liouville hx.1 e lx)
  obtain ⟨left,right⟩:=MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf
  constructor
  · obtain ⟨b,ab,bx,fb⟩:=L _ W.1
    obtain ⟨z,mem,fz,tz⟩:=upward_normal hf (by norm_num) ab (bx.trans hx.2).le left fb
    exact ⟨z,⟨⟨mem.1,(mem.2.trans bx).trans W.2⟩,fz,tz⟩,mem.2.trans bx⟩
  · obtain ⟨a,xa,ab,fa⟩:=R _ W.2
    obtain ⟨z,mem,fz,tz⟩:=upward_normal hf (hx.1.trans xa).le ab (by norm_num) fa right
    exact ⟨z,⟨⟨(W.1.trans xa).trans mem.1,mem.2⟩,fz,tz⟩,xa.trans mem.1⟩

#print axioms upward_normal
#print axioms ordinary_between_exceptional
#print axioms ordinary_before_after
end MinkowskiSeparation.MixedGrowth

