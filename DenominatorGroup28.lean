import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear8849:denominatorClear 8849 256=true:=by decide +kernel
theorem denominatorClear8857:denominatorClear 8857 256=true:=by decide +kernel
theorem denominatorClear8929:denominatorClear 8929 256=true:=by decide +kernel
theorem denominatorClear8969:denominatorClear 8969 256=true:=by decide +kernel
theorem denominatorClear9001:denominatorClear 9001 256=true:=by decide +kernel
theorem denominatorClear9041:denominatorClear 9041 256=true:=by decide +kernel
theorem denominatorClear9049:denominatorClear 9049 256=true:=by decide +kernel
theorem denominatorClear9137:denominatorClear 9137 256=true:=by decide +kernel
theorem denGroup28:∀b∈([8849,8857,8929,8969,9001,9041,9049,9137]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear8849
  · exact denominatorClear8857
  · exact denominatorClear8929
  · exact denominatorClear8969
  · exact denominatorClear9001
  · exact denominatorClear9041
  · exact denominatorClear9049
  · exact denominatorClear9137
end PowerfulEuclid.CongruentFilter
