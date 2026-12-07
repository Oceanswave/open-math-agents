import TwelveDimension
import Mathlib.Topology.DiscreteSubset
open private MinkowskiLocalSlopes.curve_secant from ThirdSlope
namespace MinkowskiLocalSlopes.Mesh.Blocks.Twelve
open Set OMA.S_oeis_a048820
def crossings (f : ℝ→ℝ) : Set ℝ:={z∈Ioo (0:ℝ) 1 | f z=curve z}
def fast (f : ℝ→ℝ) : Set ℝ:={z∈crossings f | ¬Slow f z}

theorem fast_countable {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) : (fast f).Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro z hz
  have orig:=hz
  obtain ⟨⟨hzI,hzC⟩,no⟩:=hz
  have zloc:=crossing_nine hf hzI hzC
  change ¬∀ δ>0,∃ t∈Icc (24/55:ℝ) (7/16),0 < |t-z| ∧ |t-z|<δ ∧ (f t-f z)*(t-z)≤(1/3:ℝ)*(t-z)^2 at no
  push Not at no
  obtain ⟨δ,pos,steep⟩:=no
  refine ⟨Metric.ball z δ,Metric.isOpen_ball,Set.Subset.antisymm ?_ ?_⟩
  · rintro t ⟨inside,⟨⟨htI,htC⟩,_⟩⟩
    apply Set.mem_singleton_iff.mpr
    by_contra ne
    have loc:=crossing_nine hf htI htC
    have near : |t-z|<δ:=by simpa only [Metric.mem_ball,Real.dist_eq] using inside
    have bad:=steep t loc (abs_pos.mpr (sub_ne_zero.mpr ne)) near
    rw [htC,hzC] at bad
    exact (not_lt_of_ge (MinkowskiLocalSlopes.curve_secant zloc loc)) bad
  · rintro t ht
    obtain rfl:=Set.mem_singleton_iff.mp ht
    exact ⟨Metric.mem_ball_self pos,orig⟩

theorem all_crossing_dimension {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) :
    dimH (crossings f) ≤ ENNReal.ofReal (49/50:ℝ) := by
  let C:={z∈Icc (24/55:ℝ) (7/16) | f z=curve z ∧ Slow f z}
  have sub : crossings f ⊆ fast f ∪ C := by
    intro z hz
    by_cases h : Slow f z
    · exact Or.inr ⟨crossing_nine hf hz.1 hz.2,hz.2,h⟩
    · exact Or.inl ⟨hz,h⟩
  apply le_trans (dimH_mono sub)
  rw [dimH_union,(fast_countable hf).dimH_zero]
  exact max_le zero_le (slow_crossing_dimension hf)

theorem all_crossing_image_dimension {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) :
    dimH (f '' crossings f) ≤ ENNReal.ofReal (49/50:ℝ) := by
  let S:={z∈Icc (24/55:ℝ) (7/16) | Slow f z}
  have sub : f '' crossings f ⊆ f '' fast f ∪ f '' S := by
    rintro _ ⟨z,hz,rfl⟩
    by_cases h : Slow f z
    · exact Or.inr ⟨z,⟨crossing_nine hf hz.1 hz.2,h⟩,rfl⟩
    · exact Or.inl ⟨z,⟨hz,h⟩,rfl⟩
  apply le_trans (dimH_mono sub)
  rw [dimH_union,((fast_countable hf).image f).dimH_zero]
  exact max_le zero_le (slow_image_dimension hf)
#print axioms all_crossing_dimension
#print axioms all_crossing_image_dimension
end MinkowskiLocalSlopes.Mesh.Blocks.Twelve
