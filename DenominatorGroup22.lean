import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear7001:denominatorClear 7001 256=true:=by decide +kernel
theorem denominatorClear7121:denominatorClear 7121 256=true:=by decide +kernel
theorem denominatorClear7129:denominatorClear 7129 256=true:=by decide +kernel
theorem denominatorClear7177:denominatorClear 7177 256=true:=by decide +kernel
theorem denominatorClear7193:denominatorClear 7193 256=true:=by decide +kernel
theorem denominatorClear7297:denominatorClear 7297 256=true:=by decide +kernel
theorem denominatorClear7321:denominatorClear 7321 256=true:=by decide +kernel
theorem denominatorClear7369:denominatorClear 7369 256=true:=by decide +kernel
theorem denGroup22:∀b∈([7001,7121,7129,7177,7193,7297,7321,7369]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear7001
  · exact denominatorClear7121
  · exact denominatorClear7129
  · exact denominatorClear7177
  · exact denominatorClear7193
  · exact denominatorClear7297
  · exact denominatorClear7321
  · exact denominatorClear7369
end PowerfulEuclid.CongruentFilter
