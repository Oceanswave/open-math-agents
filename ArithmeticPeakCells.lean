import CompleteSwapDetection
import SignedRowReversal
import ContactBadApproximation
import RepeatTestExcludesSeven
namespace MinkowskiSeparation.MixedGrowth.Chords.Swap
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Filter
open scoped Topology

def gridFixed (y:ℝ) : Prop :=
  ∀ n:ℕ,let i:=address y n;point n i ≤ y ∧ y ≤ point n (i+1)

def gridPeak (y:ℝ) : Prop :=
  ∃ ε:ℝ,0 < ε ∧ ∀ n j:ℕ,j≤2^n → |point n j-y|< ε →
    (j:ℝ)/(2:ℝ)^n ≤ point n j

theorem grid_fixed_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {y:ℝ}
    (unit:y∈Ico (0:ℝ) 1) (nd:Nondyadic y) : gridFixed y ↔ f y=y := by
  constructor
  · intro cells
    by_contra ne
    obtain ⟨k,large⟩:=pow_unbounded_of_one_lt (1/|f y-y|) (by norm_num : (1:ℝ)<2)
    let i:=address y k
    have fit:i<2^k:=by
      unfold i address
      apply (Nat.floor_lt (mul_nonneg (by positivity) unit.1)).mpr
      push_cast;simpa using mul_lt_mul_of_pos_left unit.2 (show 0<(2:ℝ)^k by positivity)
    have D:0 < (2:ℝ)^k:=by positivity
    obtain ⟨lo,hi⟩:=cells k
    obtain ⟨l,vl⟩:=mesh_value hf fit.le
    obtain ⟨r,vr⟩:=mesh_value hf (show i+1≤2^k by omega)
    have a:=Orbit.increasing hf l ⟨unit.1,unit.2.le⟩ lo
    have b:=Orbit.increasing hf ⟨unit.1,unit.2.le⟩ r hi
    rw [vl] at a;rw [vr] at b
    have al:=(div_le_iff₀ D).mp a
    have bl:=(le_div_iff₀ D).mp b
    have loc:=cell_address unit.1 k
    change (i:ℝ)≤(2:ℝ)^k*y ∧ (2:ℝ)^k*y< i+1 at loc
    push_cast at bl
    have cap:|f y-y| *(2:ℝ)^k≤1:=by
      rw [←abs_of_pos D,←abs_mul,abs_le];constructor <;> nlinarith only [al,bl,loc.1,loc.2]
    have g:1<((2:ℝ)^k)*|f y-y|:=(div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))).mp large
    linarith only [cap,g]
  · intro fy n;exact (fixed_cell hf unit fy nd n).2

theorem grid_peak_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {y:ℝ}
    (unit:y∈Ioo (0:ℝ) 1) (fy:f y=y) : gridPeak y ↔ IsLocalMax (fun t=>f t-t) y := by
  constructor
  · rintro ⟨ε,ep,hold⟩
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨min ε (min y (1-y)),lt_min ep (lt_min unit.1 (by linarith [unit.2])),?_⟩
    intro x near
    rw [Real.dist_eq] at near
    have xe:|x-y|< ε:=near.trans_le (min_le_left ..)
    have xx:=near.trans_le (min_le_right ..)
    have lo:=abs_lt.mp (xx.trans_le (min_le_left ..))
    have hi:=abs_lt.mp (xx.trans_le (min_le_right ..))
    have dom:x∈Ioo (0:ℝ) 1:=⟨by linarith only [lo.1],by linarith only [hi.2]⟩
    change f x-x ≤ f y-y
    rw [fy,sub_self,sub_nonpos]
    by_contra! above
    have cf:ContinuousAt f x:=hf.1.continuousAt (Icc_mem_nhds dom.1 dom.2)
    have range_:Metric.ball y ε∈𝓝 x:=Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball,Real.dist_eq] using xe)
    have good:{t:ℝ|t∈Metric.ball y ε ∧ t< f t}∈𝓝 x:=inter_mem range_ (continuousAt_id.eventually_lt cf above)
    obtain ⟨N,rows⟩:=row_at hf ⟨dom.1.le,dom.2.le⟩ good
    obtain ⟨j,fit,close_,bad⟩:=rows N le_rfl
    have ok:=hold N j fit.le (by simpa [Metric.mem_ball,Real.dist_eq] using close_)
    have v:=(mesh_value hf fit.le).2
    rw [v] at bad
    exact (not_lt_of_ge ok) bad
  · intro peak
    obtain ⟨ε,ep,all_⟩:=Metric.mem_nhds_iff.mp (show {t:ℝ|f t-t≤ f y-y}∈𝓝 y from peak)
    refine ⟨ε,ep,?_⟩
    intro n j fit near
    have val:=all_ (show point n j∈Metric.ball y ε by simpa [Metric.mem_ball,Real.dist_eq] using near)
    change f (point n j)-point n j≤ f y-y at val
    rw [(mesh_value hf fit).2,fy] at val;linarith only [val]

#print axioms grid_fixed_iff
#print axioms grid_peak_iff
end MinkowskiSeparation.MixedGrowth.Chords.Swap

