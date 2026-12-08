import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear3089:denominatorClear 3089 256=true:=by decide +kernel
theorem denominatorClear3169:denominatorClear 3169 256=true:=by decide +kernel
theorem denominatorClear3209:denominatorClear 3209 256=true:=by decide +kernel
theorem denominatorClear3217:denominatorClear 3217 256=true:=by decide +kernel
theorem denominatorClear3257:denominatorClear 3257 256=true:=by decide +kernel
theorem denominatorClear3281:denominatorClear 3281 256=true:=by decide +kernel
theorem denominatorClear3313:denominatorClear 3313 256=true:=by decide +kernel
theorem denominatorClear3361:denominatorClear 3361 256=true:=by decide +kernel
theorem denGroup10:∀b∈([3089,3169,3209,3217,3257,3281,3313,3361]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear3089
  · exact denominatorClear3169
  · exact denominatorClear3209
  · exact denominatorClear3217
  · exact denominatorClear3257
  · exact denominatorClear3281
  · exact denominatorClear3313
  · exact denominatorClear3361
end PowerfulEuclid.CongruentFilter
