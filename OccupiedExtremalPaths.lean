import DyadicOccupancyDecision
namespace MinkowskiSeparation.Bisection.Occupancy
open OMA.S_oeis_a048820 Set MixedGrowth.Chords

structure SeedNode where
  level : ℕ
  index : ℕ
  insideSeed : cell level index⊆cell 16 27549

namespace SeedNode
def start : SeedNode:=⟨16,27549,Subset.rfl⟩
def lower (v : SeedNode) : SeedNode :=
  ⟨v.level+1,2*v.index,fun _ h=>v.insideSeed ((children v.level v.index) ▸ Or.inl h)⟩
def upper (v : SeedNode) : SeedNode :=
  ⟨v.level+1,2*v.index+1,fun _ h=>v.insideSeed ((children v.level v.index) ▸ Or.inr h)⟩
def yes (test : finiteRepeatTest) (v : SeedNode) : Bool:=occupied test v.level v.index v.insideSeed
def nextNode (test : finiteRepeatTest) (rightmost : Bool) (v : SeedNode) : SeedNode :=
  if rightmost then (if v.upper.yes test then v.upper else v.lower)
  else (if v.lower.yes test then v.lower else v.upper)
def route (test : finiteRepeatTest) (rightmost : Bool) (v : SeedNode) : ℕ → SeedNode :=
  Nat.rec v (fun _ w=>nextNode test rightmost w)

theorem next_level (test : finiteRepeatTest) (side : Bool) (v : SeedNode) :
    (nextNode test side v).level=v.level+1 := by
  cases side <;> simp only [nextNode,Bool.false_eq_true,ite_false,ite_true] <;> split <;> rfl

theorem route_level (test : finiteRepeatTest) (side : Bool) (v : SeedNode) (n : ℕ) :
    (route test side v n).level=v.level+n := by
  induction n with
  | zero=>rfl
  | succ n ih=>change (nextNode test side (route test side v n)).level=_;rw [next_level,ih];omega

theorem split_mem (v : SeedNode) {x : ℝ} :
    x∈cell v.level v.index ↔ x∈cell v.lower.level v.lower.index ∨ x∈cell v.upper.level v.upper.index := by
  rw [←children v.level v.index]
  rfl

theorem left_le_right (v : SeedNode) {x y : ℝ} (lx : x∈cell v.lower.level v.lower.index)
    (ry : y∈cell v.upper.level v.upper.index) : x≤y := by
  have hx: x≤(((2*v.index:ℕ):ℝ)+1)/(2:ℝ)^(v.level+1):=lx.2
  have hy: ((2*v.index+1:ℕ):ℝ)/(2:ℝ)^(v.level+1)≤y:=ry.1
  push_cast at hx hy;exact hx.trans hy

def extreme (f : ℝ → ℝ) (side : Bool) (x : ℝ) : Prop :=
  ∀ z∈cell 16 27549, f z=z → (if side then z≤x else x≤z)

theorem retains_extreme {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (test : finiteRepeatTest)
    (v : SeedNode) (side : Bool) {x : ℝ} (inside : x∈cell v.level v.index) (fixed : f x=x)
    (extremal : extreme f side x) :
    x∈cell (nextNode test side v).level (nextNode test side v).index := by
  have halves:=(split_mem v).mp inside
  have yesIff (w : SeedNode) : w.yes test=true ↔ ∃ z∈cell w.level w.index,f z=z:=
    occupied_iff hf test w.level w.index w.insideSeed
  cases side with
  | false=>
    simp only [nextNode,Bool.false_eq_true,ite_false]
    split
    · rename_i h
      obtain ⟨y,hy,fy⟩:=(yesIff v.lower).mp h
      rcases halves with a|b
      · exact a
      · have le:x≤y:=extremal y (v.lower.insideSeed hy) fy
        rwa [le.antisymm (left_le_right v hy b)]
    · rename_i h
      exact halves.resolve_left (fun a=>h ((yesIff _).mpr ⟨x,a,fixed⟩))
  | true=>
    simp only [nextNode,ite_true]
    split
    · rename_i h
      obtain ⟨y,hy,fy⟩:=(yesIff v.upper).mp h
      rcases halves with a|b
      · have le:y≤x:=extremal y (v.upper.insideSeed hy) fy
        rwa [(left_le_right v a hy).antisymm le]
      · exact b
    · rename_i h
      exact halves.resolve_right (fun b=>h ((yesIff _).mpr ⟨x,b,fixed⟩))

theorem route_contains {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (test : finiteRepeatTest)
    {x : ℝ} (v : SeedNode) (inside : x∈cell v.level v.index) (fx : f x=x)
    (side : Bool) (extremal : extreme f side x) (n : ℕ) :
    let w:=route test side v n
    x∈cell w.level w.index := by
  induction n with
  | zero=>exact inside
  | succ n ih=>exact retains_extreme hf test _ side ih fx extremal

def endpointCode (test : finiteRepeatTest) (side : Bool) (n : ℕ) : ℕ := (route test side start n).index

theorem extreme_names {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (test : finiteRepeatTest) :
    ∃ l u:ℝ, l∈Ioo (0:ℝ) (1/2) ∧ u∈Ioo (0:ℝ) (1/2) ∧ f l=l ∧ f u=u ∧
      (∀ x∈Ioo (0:ℝ) (1/2),f x=x → l≤x ∧ x≤u) ∧
      ∀ n:ℕ, l∈cell (16+n) (endpointCode test false n) ∧ u∈cell (16+n) (endpointCode test true n) := by
  let K:={z∈cell 16 27549 | f z=z}
  have dom:cell 16 27549⊆Icc (0:ℝ) 1:=by intro t h;obtain ⟨l,r⟩:=unit h;exact ⟨l.le,by linarith⟩
  have cl:IsClosed K:=(isClosed_Icc : IsClosed (cell 16 27549)).isClosed_eq (hf.1.mono dom) continuousOn_id
  have compact:IsCompact K:=isCompact_Icc.of_isClosed_subset cl (fun _ h=>h.1 : K⊆cell 16 27549)
  obtain ⟨x,fx,path⟩:=canonical_exists hf
  have ne:K.Nonempty:=⟨x,path 0,fx⟩
  obtain ⟨l,hl,leftmost⟩:=compact.exists_isLeast ne
  obtain ⟨u,hu,rightmost⟩:=compact.exists_isGreatest ne
  refine ⟨l,u,unit hl.1,unit hu.1,hl.2,hu.2,fun y h eq=>
    ⟨leftmost ⟨lower_seed hf h eq,eq⟩,rightmost ⟨lower_seed hf h eq,eq⟩⟩,?_⟩
  intro n
  have a:=route_contains hf test start hl.1 hl.2 false (fun y h eq=>leftmost ⟨h,eq⟩) n
  have b:=route_contains hf test start hu.1 hu.2 true (fun y h eq=>rightmost ⟨h,eq⟩) n
  dsimp only at a b
  rw [route_level] at a b
  exact ⟨a,b⟩

#print axioms retains_extreme
#print axioms extreme_names
end SeedNode
end MinkowskiSeparation.Bisection.Occupancy

