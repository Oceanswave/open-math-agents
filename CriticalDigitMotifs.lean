import CriticalWordBatch0
import CriticalWordBatch1
import CriticalWordBatch2
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Bisection
def motifs : List (ℕ×ℕ):=[(9,238),(10,494),(13,4030),(11,1006),(18,128958),(39,270444459966),(36,33251359710),(44,8654220621758),(44,8654222718910),(49,276935057799102),(49,276935059896254),(49,276935127005118),(54,8861921847474110),(54,8861921849571262),(54,8861921916680126),(59,283581499117074366),(59,283581499119171518),(59,283581499186280382),(64,9074607971746379710),(64,9074607971813488574),(69,290387455095884150718),(79,297356754018185370335166)]
def avoidsMotifs (s:ℕ→Bool):Prop:=∃ T:ℕ,∀ m≥T,∀ kw∈motifs,block s m kw.1≠kw.2
theorem maximum_motifs {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x):
    avoidsMotifs (bit x):=by
  obtain ⟨T,all_⟩:=supporting_blocks hf unit fx nd peak
  refine ⟨T,?_⟩
  intro m late kw mem
  have clear_:=all_ m late
  simp only [motifs,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact forbid_pair33 clear_
  · exact forbid_pair43 clear_
  · exact forbid_pair55 clear_
  · exact forbid_pair53 clear_
  · exact forbid_shortGap clear_
  · exact forbid_gaps22 clear_
  · exact forbid_longGap clear_
  · exact forbid_gaps32 clear_
  · exact forbid_gaps23 clear_
  · exact forbid_gaps42 clear_
  · exact forbid_gaps33 clear_
  · exact forbid_gaps24 clear_
  · exact forbid_gaps52 clear_
  · exact forbid_gaps43 clear_
  · exact forbid_gaps34 clear_
  · exact forbid_gaps62 clear_
  · exact forbid_gaps53 clear_
  · exact forbid_gaps44 clear_
  · exact forbid_gaps63 clear_
  · exact forbid_gaps54 clear_
  · exact forbid_gaps64 clear_
  · exact forbid_gaps66 clear_
#print axioms maximum_motifs
end MinkowskiSeparation.MixedGrowth.Chords
