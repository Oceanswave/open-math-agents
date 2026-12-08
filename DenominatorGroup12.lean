import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear3793:denominatorClear 3793 256=true:=by decide +kernel
theorem denominatorClear3833:denominatorClear 3833 256=true:=by decide +kernel
theorem denominatorClear3881:denominatorClear 3881 256=true:=by decide +kernel
theorem denominatorClear3889:denominatorClear 3889 256=true:=by decide +kernel
theorem denominatorClear3929:denominatorClear 3929 256=true:=by decide +kernel
theorem denominatorClear3961:denominatorClear 3961 256=true:=by decide +kernel
theorem denominatorClear3977:denominatorClear 3977 256=true:=by decide +kernel
theorem denominatorClear4049:denominatorClear 4049 256=true:=by decide +kernel
theorem denGroup12:∀b∈([3793,3833,3881,3889,3929,3961,3977,4049]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear3793
  · exact denominatorClear3833
  · exact denominatorClear3881
  · exact denominatorClear3889
  · exact denominatorClear3929
  · exact denominatorClear3961
  · exact denominatorClear3977
  · exact denominatorClear4049
end PowerfulEuclid.CongruentFilter
