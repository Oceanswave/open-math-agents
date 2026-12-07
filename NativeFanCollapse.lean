import TenBranchEquivalence
import NativeFanReduction
open private MinkowskiSeparation.Bisection.FanDecision.eventual_iff from TenBranchEquivalence
namespace MinkowskiSeparation.Bisection.FanDecision
open MinkowskiSeparation.Bisection
theorem collapse_narrow_candidate : OMA.R_oeis_a048820_R1_H3_R13_H1_R1_H1_R1.H2:=by
  intro n
  change 0 < margin (registers n) →
    (probeFlag 1 true (registers n)=false ∧
      (probeFlag 2 false (registers n)=true →
      ∀ i:ℕ,i ≤ lastProbe (registers n) → i∈branchList (lastProbe (registers n)) →
        ∃ d:ℕ,extinct d (outerBranch (registers n) i)=true)) →
    ∃ d:ℕ,extinct d (other (registers n))=true
  rintro mp ⟨no,children_⟩
  cases flag:probeFlag 2 false (registers n) with
  | false=>exact ⟨_,finite_clear_of_flag n mp.le flag⟩
  | true=>
    apply (MinkowskiSeparation.Bisection.FanDecision.eventual_iff _).mpr
    intro live
    obtain ⟨i,it,mem,sub⟩:=(ten_on_path n mp.le no).mp live
    obtain ⟨d,dead⟩:=children_ flag i it mem
    have neg:=sub d
    rw [dead] at neg;contradiction

end MinkowskiSeparation.Bisection.FanDecision
#print axioms MinkowskiSeparation.Bisection.FanDecision.collapse_narrow_candidate
