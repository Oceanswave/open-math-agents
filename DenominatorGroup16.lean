import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear5113:denominatorClear 5113 256=true:=by decide +kernel
theorem denominatorClear5153:denominatorClear 5153 256=true:=by decide +kernel
theorem denominatorClear5209:denominatorClear 5209 256=true:=by decide +kernel
theorem denominatorClear5233:denominatorClear 5233 256=true:=by decide +kernel
theorem denominatorClear5273:denominatorClear 5273 256=true:=by decide +kernel
theorem denominatorClear5297:denominatorClear 5297 256=true:=by decide +kernel
theorem denominatorClear5321:denominatorClear 5321 256=true:=by decide +kernel
theorem denominatorClear5393:denominatorClear 5393 256=true:=by decide +kernel
theorem denGroup16:∀b∈([5113,5153,5209,5233,5273,5297,5321,5393]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear5113
  · exact denominatorClear5153
  · exact denominatorClear5209
  · exact denominatorClear5233
  · exact denominatorClear5273
  · exact denominatorClear5297
  · exact denominatorClear5321
  · exact denominatorClear5393
end PowerfulEuclid.CongruentFilter
