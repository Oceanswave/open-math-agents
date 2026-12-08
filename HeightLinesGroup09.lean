import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine3529:clearLines 3529 3529=true:=by decide +kernel
theorem checkedLine3593:clearLines 3593 3593=true:=by decide +kernel
theorem checkedLine3617:clearLines 3617 3617=true:=by decide +kernel
theorem checkedLine3673:clearLines 3673 3673=true:=by decide +kernel
theorem checkedLine3761:clearLines 3761 3761=true:=by decide +kernel
theorem checkedLine3769:clearLines 3769 3769=true:=by decide +kernel
theorem checkedLine3793:clearLines 3793 3793=true:=by decide +kernel
theorem checkedLine3833:clearLines 3833 3833=true:=by decide +kernel
theorem checkedLine3881:clearLines 3881 3881=true:=by decide +kernel
theorem checkedLine3889:clearLines 3889 3889=true:=by decide +kernel
theorem group09:∀bp∈([(3529,3529),(3593,3593),(3617,3617),(3673,3673),(3761,3761),(3769,3769),(3793,3793),(3833,3833),(3881,3881),(3889,3889)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine3529
  · exact checkedLine3593
  · exact checkedLine3617
  · exact checkedLine3673
  · exact checkedLine3761
  · exact checkedLine3769
  · exact checkedLine3793
  · exact checkedLine3833
  · exact checkedLine3881
  · exact checkedLine3889
end PowerfulEuclid.CongruentFilter
