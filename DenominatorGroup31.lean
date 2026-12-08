import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear9817:denominatorClear 9817 256=true:=by decide +kernel
theorem denominatorClear9833:denominatorClear 9833 256=true:=by decide +kernel
theorem denominatorClear9929:denominatorClear 9929 256=true:=by decide +kernel
theorem denGroup31:∀b∈([9817,9833,9929]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl
  · exact denominatorClear9817
  · exact denominatorClear9833
  · exact denominatorClear9929
end PowerfulEuclid.CongruentFilter
