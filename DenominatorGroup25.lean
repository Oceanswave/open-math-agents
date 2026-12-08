import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear7913:denominatorClear 7913 256=true:=by decide +kernel
theorem denominatorClear7937:denominatorClear 7937 256=true:=by decide +kernel
theorem denominatorClear7993:denominatorClear 7993 256=true:=by decide +kernel
theorem denominatorClear8009:denominatorClear 8009 256=true:=by decide +kernel
theorem denominatorClear8089:denominatorClear 8089 256=true:=by decide +kernel
theorem denominatorClear8161:denominatorClear 8161 256=true:=by decide +kernel
theorem denominatorClear8209:denominatorClear 8209 256=true:=by decide +kernel
theorem denominatorClear8233:denominatorClear 8233 256=true:=by decide +kernel
theorem denGroup25:∀b∈([7913,7937,7993,8009,8089,8161,8209,8233]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear7913
  · exact denominatorClear7937
  · exact denominatorClear7993
  · exact denominatorClear8009
  · exact denominatorClear8089
  · exact denominatorClear8161
  · exact denominatorClear8209
  · exact denominatorClear8233
end PowerfulEuclid.CongruentFilter
