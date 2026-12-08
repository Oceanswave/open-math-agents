import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear2153:denominatorClear 2153 256=true:=by decide +kernel
theorem denominatorClear2161:denominatorClear 2161 256=true:=by decide +kernel
theorem denominatorClear2273:denominatorClear 2273 256=true:=by decide +kernel
theorem denominatorClear2281:denominatorClear 2281 256=true:=by decide +kernel
theorem denominatorClear2297:denominatorClear 2297 256=true:=by decide +kernel
theorem denominatorClear2377:denominatorClear 2377 256=true:=by decide +kernel
theorem denominatorClear2393:denominatorClear 2393 256=true:=by decide +kernel
theorem denominatorClear2441:denominatorClear 2441 256=true:=by decide +kernel
theorem denGroup07:∀b∈([2153,2161,2273,2281,2297,2377,2393,2441]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear2153
  · exact denominatorClear2161
  · exact denominatorClear2273
  · exact denominatorClear2281
  · exact denominatorClear2297
  · exact denominatorClear2377
  · exact denominatorClear2393
  · exact denominatorClear2441
end PowerfulEuclid.CongruentFilter
