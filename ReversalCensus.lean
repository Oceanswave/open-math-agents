import ReversalDescent
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh Finset

instance (n i : ℕ) : Decidable (reversedEdge n i) := by unfold reversedEdge;infer_instance

def reversedEdges (n : ℕ) := (Finset.range (2^n)).filter (reversedEdge n)
def newReversals (n : ℕ) := (reversedEdges (n+1)).filter fun j => ¬reversedEdge n (j/2)

@[simp] theorem mem_reversedEdges {n i : ℕ} : i ∈ reversedEdges n ↔ reversedEdge n i := by
  simp only [reversedEdges,mem_filter,mem_range]
  exact ⟨And.right,fun h=>⟨h.1,h⟩⟩

def reversedChild (n i : ℕ) := if reversedEdge (n+1) (2*i) then 2*i else 2*i+1

theorem child_on_edge {n i : ℕ} (hi:reversedEdge n i) :
    reversedEdge (n+1) (reversedChild n i) := by
  unfold reversedChild
  split <;> rename_i h
  · exact h
  · exact (edge_children hi).1.resolve_left h

@[simp] theorem child_parent (n i : ℕ) : reversedChild n i/2=i := by
  unfold reversedChild
  split <;> omega

theorem child_unique {n j : ℕ} (w:reversedEdge (n+1) j) (old:reversedEdge n (j/2)) :
    reversedChild n (j/2)=j := by
  have excl:=(edge_children old).2
  unfold reversedChild
  by_cases h:j=2*(j/2)
  · simp [←h,w]
  · have eq:j=2*(j/2)+1:=by omega
    have right:reversedEdge (n+1) (2*(j/2)+1):=eq ▸ w
    have left:¬reversedEdge (n+1) (2*(j/2)):=fun hit=>excl ⟨hit,right⟩
    simp [left,eq.symm]

theorem reversal_count_step (n : ℕ) :
    (reversedEdges (n+1)).card=(reversedEdges n).card+(newReversals n).card := by
  let inherited := (reversedEdges n).image (reversedChild n)
  have same:reversedEdges (n+1)=inherited ∪ newReversals n := by
    ext j
    simp only [inherited,newReversals,mem_union,mem_image,mem_filter,mem_reversedEdges]
    constructor
    · intro w
      by_cases old:reversedEdge n (j/2)
      · exact Or.inl ⟨j/2,old,child_unique w old⟩
      · exact Or.inr ⟨w,old⟩
    · rintro (⟨i,wi,rfl⟩|⟨hit,_⟩)
      · exact child_on_edge wi
      · exact hit
  have dis:Disjoint inherited (newReversals n) := by
    rw [Finset.disjoint_left]
    intro j h fresh
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
    exact (mem_filter.mp fresh).2 (by simpa using hi)
  have inj:Function.Injective (reversedChild n):=fun i j h=>by
    simpa using congrArg (fun v:ℕ=>v/2) h
  rw [same,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ inj]

theorem reversal_counts_monotone : Monotone (fun n=>(reversedEdges n).card) :=
  monotone_nat_of_le_succ (fun n=>by rw [reversal_count_step];omega)

#print axioms child_unique
#print axioms reversal_count_step
#print axioms reversal_counts_monotone
end MinkowskiSeparation.MixedGrowth.Chords

