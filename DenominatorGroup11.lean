import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear3433:denominatorClear 3433 256=true:=by decide +kernel
theorem denominatorClear3449:denominatorClear 3449 256=true:=by decide +kernel
theorem denominatorClear3529:denominatorClear 3529 256=true:=by decide +kernel
theorem denominatorClear3593:denominatorClear 3593 256=true:=by decide +kernel
theorem denominatorClear3617:denominatorClear 3617 256=true:=by decide +kernel
theorem denominatorClear3673:denominatorClear 3673 256=true:=by decide +kernel
theorem denominatorClear3761:denominatorClear 3761 256=true:=by decide +kernel
theorem denominatorClear3769:denominatorClear 3769 256=true:=by decide +kernel
theorem denGroup11:∀b∈([3433,3449,3529,3593,3617,3673,3761,3769]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear3433
  · exact denominatorClear3449
  · exact denominatorClear3529
  · exact denominatorClear3593
  · exact denominatorClear3617
  · exact denominatorClear3673
  · exact denominatorClear3761
  · exact denominatorClear3769
end PowerfulEuclid.CongruentFilter
