import AllExceptionValueSum
import NoeVerified
namespace FourthKernel.Tail
open Finset OMA.S_oeis_a121571

theorem all_exception_population:allExceptionValues.card=31332338304:=by
  have zero:Rep 0:=⟨∅,by simp,by simp⟩
  have same:({n:ℕ | 0<n ∧ ¬Rep n}:Set ℕ)=(allExceptionValues:Set ℕ):=by
    ext n
    change (0<n ∧ ¬Rep n) ↔ n∈allExceptionValues
    rw [mem_all_exception]
    exact ⟨And.right,fun bad=>⟨Nat.pos_of_ne_zero (fun e=>bad (e ▸ zero)),bad⟩⟩
  have h:=FourthKernel.noe.2.2
  rwa [same,Set.ncard_coe_finset] at h

#print axioms all_exception_population
end FourthKernel.Tail

