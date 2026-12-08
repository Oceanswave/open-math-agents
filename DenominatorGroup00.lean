import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear41:denominatorClear 41 256=true:=by decide +kernel
theorem denominatorClear73:denominatorClear 73 256=true:=by decide +kernel
theorem denominatorClear89:denominatorClear 89 256=true:=by decide +kernel
theorem denominatorClear137:denominatorClear 137 256=true:=by decide +kernel
theorem denominatorClear233:denominatorClear 233 256=true:=by decide +kernel
theorem denominatorClear241:denominatorClear 241 256=true:=by decide +kernel
theorem denominatorClear281:denominatorClear 281 256=true:=by decide +kernel
theorem denominatorClear313:denominatorClear 313 256=true:=by decide +kernel
theorem denGroup00:∀b∈([41,73,89,137,233,241,281,313]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear41
  · exact denominatorClear73
  · exact denominatorClear89
  · exact denominatorClear137
  · exact denominatorClear233
  · exact denominatorClear241
  · exact denominatorClear281
  · exact denominatorClear313
end PowerfulEuclid.CongruentFilter
