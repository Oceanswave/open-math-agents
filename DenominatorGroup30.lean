import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear9497:denominatorClear 9497 256=true:=by decide +kernel
theorem denominatorClear9521:denominatorClear 9521 256=true:=by decide +kernel
theorem denominatorClear9601:denominatorClear 9601 256=true:=by decide +kernel
theorem denominatorClear9673:denominatorClear 9673 256=true:=by decide +kernel
theorem denominatorClear9689:denominatorClear 9689 256=true:=by decide +kernel
theorem denominatorClear9697:denominatorClear 9697 256=true:=by decide +kernel
theorem denominatorClear9721:denominatorClear 9721 256=true:=by decide +kernel
theorem denominatorClear9769:denominatorClear 9769 256=true:=by decide +kernel
theorem denGroup30:∀b∈([9497,9521,9601,9673,9689,9697,9721,9769]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear9497
  · exact denominatorClear9521
  · exact denominatorClear9601
  · exact denominatorClear9673
  · exact denominatorClear9689
  · exact denominatorClear9697
  · exact denominatorClear9721
  · exact denominatorClear9769
end PowerfulEuclid.CongruentFilter
