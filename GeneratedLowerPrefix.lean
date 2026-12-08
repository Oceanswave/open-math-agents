import BlockFareyJumps
import LowerFixedBisection

namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump MinkowskiSeparation.Bisection OMA.S_oeis_a048820 Set

theorem generated_lower_prefix {ds:List ℕ} {n:ℕ} (ok:blockPrefix ds n=true)
    {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    ∃ j:ℕ,j<2^n ∧ ∀ x∈Ioo (0:ℝ) (1/2), f x=x → x∈cell n j:=by
  obtain ⟨j,held,fit⟩:=verified_block_prefix ok
  have unique:UniqueAt n j:=(locked_depth held (n:=n) rfl).2
  refine ⟨j,fit,?_⟩
  intro x half fx
  obtain ⟨i,hi,mem,live⟩:=fixed_live hf (lower_seed hf half fx) fx n
  exact (unique i hi live) ▸ mem

#print axioms generated_lower_prefix
#print axioms MinkowskiSeparation.Jump.packed_merge
#print axioms MinkowskiSeparation.Jump.word128_valid
end MinkowskiSeparation.CenterGrowth

