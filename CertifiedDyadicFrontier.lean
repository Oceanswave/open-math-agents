import UnconditionalCellDecision
namespace MinkowskiSeparation.Bisection.Occupancy.SeedNode
open Set OMA.S_oeis_a048820 MixedGrowth.Chords

def fixedCells : ℕ → List SeedNode
  | 0=>[start]
  | n+1=>(fixedCells n).flatMap fun v=>[v.lower,v.upper].filter containsFixed

def lowerSamples (n:ℕ):Finset ℚ:=((fixedCells n).map midpointQ).toFinset

theorem fixedCells_level {n:ℕ} {v:SeedNode} (h:v∈fixedCells n):v.level=16+n:=by
  induction n generalizing v with
  | zero=>simp only [fixedCells,List.mem_singleton] at h;subst v;rfl
  | succ n ih=>
    obtain ⟨u,um,h⟩:=List.mem_flatMap.mp h
    have alt:v=u.lower ∨ v=u.upper:=by
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using (List.mem_filter.mp h).1
    rcases alt with rfl|rfl <;> change u.level+1=_ <;> rw [ih um] <;> omega

theorem fixedCells_hit {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n:ℕ} {v:SeedNode} (h:v∈fixedCells n):
    ∃x∈cell v.level v.index,f x=x:=by
  cases n with
  | zero=>
    simp only [fixedCells,List.mem_singleton] at h;subst v
    obtain ⟨x,fx,path⟩:=canonical_exists hf
    exact ⟨x,path 0,fx⟩
  | succ n=>
    obtain ⟨u,_,c⟩:=List.mem_flatMap.mp h
    exact (containsFixed_iff hf v).mp (List.mem_filter.mp c).2

theorem fixedCells_cover {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (n:ℕ):∃v∈fixedCells n,x∈cell v.level v.index:=by
  induction n with
  | zero=>exact ⟨start,List.mem_singleton_self _,lower_seed hf half fx⟩
  | succ n ih=>
    obtain ⟨v,vm,loc⟩:=ih
    rcases (split_mem v).mp loc with h|h
    · exact ⟨v.lower,List.mem_flatMap.mpr ⟨v,vm,List.mem_filter.mpr
        ⟨by simp,(containsFixed_iff hf _).mpr ⟨x,h,fx⟩⟩⟩,h⟩
    · exact ⟨v.upper,List.mem_flatMap.mpr ⟨v,vm,List.mem_filter.mpr
        ⟨by simp,(containsFixed_iff hf _).mpr ⟨x,h,fx⟩⟩⟩,h⟩

theorem sample_near_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (n:ℕ):
    ∃q∈lowerSamples n,dist x (q:ℝ)≤1/(2:ℝ)^(17+n):=by
  obtain ⟨v,vm,loc⟩:=fixedCells_cover hf half fx n
  refine ⟨v.midpointQ,List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,vm,rfl⟩),?_⟩
  simpa only [fixedCells_level vm,show 16+n+1=17+n by omega] using midpoint_error v loc

theorem fixed_near_sample {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n:ℕ} {q:ℚ} (h:q∈lowerSamples n):
    ∃x∈Ioo (0:ℝ) (1/2),f x=x ∧ dist (q:ℝ) x≤1/(2:ℝ)^(17+n):=by
  obtain ⟨v,vm,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp h)
  obtain ⟨x,loc,fx⟩:=fixedCells_hit hf vm
  refine ⟨x,unit (v.insideSeed loc),fx,?_⟩
  simpa only [dist_comm (v.midpointQ:ℝ) x,fixedCells_level vm,show 16+n+1=17+n by omega] using midpoint_error v loc

#print axioms fixedCells_hit
#print axioms fixedCells_cover
end MinkowskiSeparation.Bisection.Occupancy.SeedNode

