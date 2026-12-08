import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear977:denominatorClear 977 256=true:=by decide +kernel
theorem denominatorClear1009:denominatorClear 1009 256=true:=by decide +kernel
theorem denominatorClear1033:denominatorClear 1033 256=true:=by decide +kernel
theorem denominatorClear1049:denominatorClear 1049 256=true:=by decide +kernel
theorem denominatorClear1097:denominatorClear 1097 256=true:=by decide +kernel
theorem denominatorClear1129:denominatorClear 1129 256=true:=by decide +kernel
theorem denominatorClear1193:denominatorClear 1193 256=true:=by decide +kernel
theorem denominatorClear1201:denominatorClear 1201 256=true:=by decide +kernel
theorem denGroup03:∀b∈([977,1009,1033,1049,1097,1129,1193,1201]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear977
  · exact denominatorClear1009
  · exact denominatorClear1033
  · exact denominatorClear1049
  · exact denominatorClear1097
  · exact denominatorClear1129
  · exact denominatorClear1193
  · exact denominatorClear1201
end PowerfulEuclid.CongruentFilter
