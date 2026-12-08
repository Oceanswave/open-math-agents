import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear9161:denominatorClear 9161 256=true:=by decide +kernel
theorem denominatorClear9209:denominatorClear 9209 256=true:=by decide +kernel
theorem denominatorClear9241:denominatorClear 9241 256=true:=by decide +kernel
theorem denominatorClear9257:denominatorClear 9257 256=true:=by decide +kernel
theorem denominatorClear9337:denominatorClear 9337 256=true:=by decide +kernel
theorem denominatorClear9377:denominatorClear 9377 256=true:=by decide +kernel
theorem denominatorClear9433:denominatorClear 9433 256=true:=by decide +kernel
theorem denominatorClear9473:denominatorClear 9473 256=true:=by decide +kernel
theorem denGroup29:∀b∈([9161,9209,9241,9257,9337,9377,9433,9473]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear9161
  · exact denominatorClear9209
  · exact denominatorClear9241
  · exact denominatorClear9257
  · exact denominatorClear9337
  · exact denominatorClear9377
  · exact denominatorClear9433
  · exact denominatorClear9473
end PowerfulEuclid.CongruentFilter
