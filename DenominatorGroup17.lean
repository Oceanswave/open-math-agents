import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear5417:denominatorClear 5417 256=true:=by decide +kernel
theorem denominatorClear5441:denominatorClear 5441 256=true:=by decide +kernel
theorem denominatorClear5449:denominatorClear 5449 256=true:=by decide +kernel
theorem denominatorClear5521:denominatorClear 5521 256=true:=by decide +kernel
theorem denominatorClear5569:denominatorClear 5569 256=true:=by decide +kernel
theorem denominatorClear5641:denominatorClear 5641 256=true:=by decide +kernel
theorem denominatorClear5657:denominatorClear 5657 256=true:=by decide +kernel
theorem denominatorClear5689:denominatorClear 5689 256=true:=by decide +kernel
theorem denGroup17:∀b∈([5417,5441,5449,5521,5569,5641,5657,5689]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear5417
  · exact denominatorClear5441
  · exact denominatorClear5449
  · exact denominatorClear5521
  · exact denominatorClear5569
  · exact denominatorClear5641
  · exact denominatorClear5657
  · exact denominatorClear5689
end PowerfulEuclid.CongruentFilter
