import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear4337:denominatorClear 4337 256=true:=by decide +kernel
theorem denominatorClear4409:denominatorClear 4409 256=true:=by decide +kernel
theorem denominatorClear4441:denominatorClear 4441 256=true:=by decide +kernel
theorem denominatorClear4457:denominatorClear 4457 256=true:=by decide +kernel
theorem denominatorClear4513:denominatorClear 4513 256=true:=by decide +kernel
theorem denominatorClear4649:denominatorClear 4649 256=true:=by decide +kernel
theorem denominatorClear4657:denominatorClear 4657 256=true:=by decide +kernel
theorem denominatorClear4673:denominatorClear 4673 256=true:=by decide +kernel
theorem denGroup14:∀b∈([4337,4409,4441,4457,4513,4649,4657,4673]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear4337
  · exact denominatorClear4409
  · exact denominatorClear4441
  · exact denominatorClear4457
  · exact denominatorClear4513
  · exact denominatorClear4649
  · exact denominatorClear4657
  · exact denominatorClear4673
end PowerfulEuclid.CongruentFilter
