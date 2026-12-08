import SmallPrimeTranslations
namespace FourthKernel.Tail
open Set OMA.S_oeis_a121571

def exceptions (r:ℕ) : Set ℕ:={j|¬Rep (240*j+r)}

theorem exception_set_finite (r:ℕ) : (exceptions r).Finite := by
  refine (finite_Iic (340250525752:ℕ)).subset ?_
  intro j bad
  by_contra! high
  exact bad (NoePrior.upper _ (by change ¬j≤340250525752 at high;omega))

theorem transfer {r s:ℕ} (step:∀ j:ℕ,¬Rep (240*j+s) ↔ j<2 ∨ 2≤ j ∧ ¬Rep (240*(j-2)+r)) :
    exceptions s=({0,1}:Set ℕ)∪((fun j:ℕ=>j+2) '' exceptions r) ∧
    (exceptions s).ncard=(exceptions r).ncard+2 := by
  have eq:exceptions s=({0,1}:Set ℕ)∪((fun j:ℕ=>j+2) '' exceptions r):=by
    ext j
    change ¬Rep (240*j+s) ↔ _
    rw [step]
    simp only [mem_union,mem_insert_iff,mem_singleton_iff,mem_image]
    constructor
    · rintro (small|⟨big,bad⟩)
      · left;omega
      · exact Or.inr ⟨j-2,bad,by omega⟩
    · rintro ((rfl|rfl)|⟨i,bad,rfl⟩)
      · left;omega
      · left;omega
      · exact Or.inr ⟨by omega,by simpa [exceptions] using bad⟩
  refine ⟨eq,?_⟩
  have disj:Disjoint ({0,1}:Set ℕ) ((fun j:ℕ=>j+2) '' exceptions r):=by
    rw [Set.disjoint_left];intro j small
    rintro ⟨i,_,rfl⟩
    simp at small
  rw [eq,Set.ncard_union_eq disj (by simp) ((exception_set_finite r).image _),
    Set.ncard_pair (by decide),Set.ncard_image_of_injective _ (fun a b h=>by change a+2=b+2 at h;omega)]
  omega

theorem three_to_five_count {r:ℕ} (lo:109≤ r) (hi:r≤144) :
    (exceptions (r+64)).ncard=(exceptions r).ncard+2:=(transfer (exceptions_544 lo hi)).2

theorem five_count {r:ℕ} (lo:78≤ r) (hi:r≤94) :
    (exceptions (r+145)).ncard=(exceptions r).ncard+2:=(transfer (exceptions_625 lo hi)).2

#print axioms transfer
#print axioms three_to_five_count
#print axioms five_count
end FourthKernel.Tail

