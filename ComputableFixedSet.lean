import OccupiedExtremalPaths
import Mathlib.Topology.MetricSpace.HausdorffDistance
namespace MinkowskiSeparation.Bisection.Occupancy.SeedNode
open OMA.S_oeis_a048820 Set MixedGrowth.Chords

def occupiedChildren (test : finiteRepeatTest) (v : SeedNode) : List SeedNode :=
  [v.lower,v.upper].filter (yes test)

def frontier (test : finiteRepeatTest) : ℕ → List SeedNode
  | 0=>[start]
  | n+1=>(frontier test n).flatMap (occupiedChildren test)

def midpointQ (v : SeedNode) : ℚ := ((2*v.index+1:ℕ):ℚ)/2^(v.level+1)
def samples (test : finiteRepeatTest) (n : ℕ) : List ℚ := (frontier test n).map midpointQ

theorem level_of_mem {test : finiteRepeatTest} {n : ℕ} {v : SeedNode}
    (h : v∈frontier test n) : v.level=16+n := by
  induction n generalizing v with
  | zero=>simp only [frontier,List.mem_singleton] at h;subst v;rfl
  | succ n ih=>
    obtain ⟨u,um,child⟩:=List.mem_flatMap.mp h
    have alt: v=u.lower ∨ v=u.upper:=by
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using (List.mem_filter.mp child).1
    rcases alt with rfl|rfl <;> change u.level+1=_ <;> rw [ih um] <;> omega

theorem occupied_of_mem {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {test : finiteRepeatTest}
    {n : ℕ} {v : SeedNode} (h : v∈frontier test n) : ∃ x∈cell v.level v.index,f x=x := by
  cases n with
  | zero=>
    simp only [frontier,List.mem_singleton] at h;subst v
    obtain ⟨x,fx,path⟩:=canonical_exists hf
    exact ⟨x,path 0,fx⟩
  | succ n=>
    obtain ⟨u,_,child⟩:=List.mem_flatMap.mp h
    exact (occupied_iff hf test v.level v.index v.insideSeed).mp (List.mem_filter.mp child).2

theorem frontier_covers {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (test : finiteRepeatTest)
    {x : ℝ} (half : x∈Ioo (0:ℝ) (1/2)) (fixed : f x=x) (n : ℕ) :
    ∃ v∈frontier test n,x∈cell v.level v.index := by
  induction n with
  | zero=>exact ⟨start,List.mem_singleton_self _,lower_seed hf half fixed⟩
  | succ n ih=>
    obtain ⟨v,vm,loc⟩:=ih
    rcases (split_mem v).mp loc with h|h
    · refine ⟨v.lower,List.mem_flatMap.mpr ⟨v,vm,List.mem_filter.mpr ⟨by simp,?_⟩⟩,h⟩
      exact (occupied_iff hf test _ _ v.lower.insideSeed).mpr ⟨x,h,fixed⟩
    · refine ⟨v.upper,List.mem_flatMap.mpr ⟨v,vm,List.mem_filter.mpr ⟨by simp,?_⟩⟩,h⟩
      exact (occupied_iff hf test _ _ v.upper.insideSeed).mpr ⟨x,h,fixed⟩

theorem midpoint_error (v : SeedNode) {x : ℝ} (h : x∈cell v.level v.index) :
    dist x (v.midpointQ:ℝ)≤1/(2:ℝ)^(v.level+1) := by
  obtain ⟨l,r⟩:=mem_cell.mp h
  have p:0<(2:ℝ)^v.level:=by positivity
  rw [Real.dist_eq]
  unfold midpointQ
  push_cast
  rw [pow_succ]
  apply abs_le.mpr
  constructor
  · have low:= (div_le_iff₀ (show 0<(2:ℝ)^v.level*2 by positivity)).mpr
      (show (2*(v.index:ℝ)+1)-1≤x*((2:ℝ)^v.level*2) by linarith only [l])
    rw [sub_div] at low;linarith
  · have up:= (le_div_iff₀ (show 0<(2:ℝ)^v.level*2 by positivity)).mpr
      (show x*((2:ℝ)^v.level*2)≤(2*(v.index:ℝ)+1)+1 by linarith only [r])
    rw [add_div] at up;linarith

theorem fixed_set_approximation {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (test : finiteRepeatTest)
    (n : ℕ) : Metric.hausdorffDist {x∈Ioo (0:ℝ) (1/2) | f x=x}
      ((fun z:ℚ=>(z:ℝ)) '' (↑(samples test n).toFinset : Set ℚ))≤1/(2:ℝ)^(16+n+1) := by
  apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
  · rintro x ⟨half,fixed⟩
    obtain ⟨v,vm,loc⟩:=frontier_covers hf test half fixed n
    refine ⟨v.midpointQ,⟨v.midpointQ,List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,vm,rfl⟩),rfl⟩,?_⟩
    simpa only [level_of_mem vm] using midpoint_error v loc
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨v,vm,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hq)
    obtain ⟨x,loc,fx⟩:=occupied_of_mem hf vm
    refine ⟨x,⟨unit (v.insideSeed loc),fx⟩,?_⟩
    rw [dist_comm]
    simpa only [level_of_mem vm] using midpoint_error v loc

#print axioms frontier_covers
#print axioms fixed_set_approximation
end MinkowskiSeparation.Bisection.Occupancy.SeedNode

