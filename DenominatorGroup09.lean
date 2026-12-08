import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear2729:denominatorClear 2729 256=true:=by decide +kernel
theorem denominatorClear2777:denominatorClear 2777 256=true:=by decide +kernel
theorem denominatorClear2857:denominatorClear 2857 256=true:=by decide +kernel
theorem denominatorClear2953:denominatorClear 2953 256=true:=by decide +kernel
theorem denominatorClear2969:denominatorClear 2969 256=true:=by decide +kernel
theorem denominatorClear3001:denominatorClear 3001 256=true:=by decide +kernel
theorem denominatorClear3041:denominatorClear 3041 256=true:=by decide +kernel
theorem denominatorClear3049:denominatorClear 3049 256=true:=by decide +kernel
theorem denGroup09:∀b∈([2729,2777,2857,2953,2969,3001,3041,3049]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear2729
  · exact denominatorClear2777
  · exact denominatorClear2857
  · exact denominatorClear2953
  · exact denominatorClear2969
  · exact denominatorClear3001
  · exact denominatorClear3041
  · exact denominatorClear3049
end PowerfulEuclid.CongruentFilter
