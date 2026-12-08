import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear8249:denominatorClear 8249 256=true:=by decide +kernel
theorem denominatorClear8273:denominatorClear 8273 256=true:=by decide +kernel
theorem denominatorClear8297:denominatorClear 8297 256=true:=by decide +kernel
theorem denominatorClear8329:denominatorClear 8329 256=true:=by decide +kernel
theorem denominatorClear8353:denominatorClear 8353 256=true:=by decide +kernel
theorem denominatorClear8369:denominatorClear 8369 256=true:=by decide +kernel
theorem denominatorClear8377:denominatorClear 8377 256=true:=by decide +kernel
theorem denominatorClear8513:denominatorClear 8513 256=true:=by decide +kernel
theorem denGroup26:∀b∈([8249,8273,8297,8329,8353,8369,8377,8513]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear8249
  · exact denominatorClear8273
  · exact denominatorClear8297
  · exact denominatorClear8329
  · exact denominatorClear8353
  · exact denominatorClear8369
  · exact denominatorClear8377
  · exact denominatorClear8513
end PowerfulEuclid.CongruentFilter
