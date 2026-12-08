import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear4729:denominatorClear 4729 256=true:=by decide +kernel
theorem denominatorClear4793:denominatorClear 4793 256=true:=by decide +kernel
theorem denominatorClear4801:denominatorClear 4801 256=true:=by decide +kernel
theorem denominatorClear4889:denominatorClear 4889 256=true:=by decide +kernel
theorem denominatorClear4937:denominatorClear 4937 256=true:=by decide +kernel
theorem denominatorClear4969:denominatorClear 4969 256=true:=by decide +kernel
theorem denominatorClear5009:denominatorClear 5009 256=true:=by decide +kernel
theorem denominatorClear5081:denominatorClear 5081 256=true:=by decide +kernel
theorem denGroup15:∀b∈([4729,4793,4801,4889,4937,4969,5009,5081]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear4729
  · exact denominatorClear4793
  · exact denominatorClear4801
  · exact denominatorClear4889
  · exact denominatorClear4937
  · exact denominatorClear4969
  · exact denominatorClear5009
  · exact denominatorClear5081
end PowerfulEuclid.CongruentFilter
