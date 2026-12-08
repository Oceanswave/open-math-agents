import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear1801:denominatorClear 1801 256=true:=by decide +kernel
theorem denominatorClear1913:denominatorClear 1913 256=true:=by decide +kernel
theorem denominatorClear1993:denominatorClear 1993 256=true:=by decide +kernel
theorem denominatorClear2017:denominatorClear 2017 256=true:=by decide +kernel
theorem denominatorClear2081:denominatorClear 2081 256=true:=by decide +kernel
theorem denominatorClear2089:denominatorClear 2089 256=true:=by decide +kernel
theorem denominatorClear2113:denominatorClear 2113 256=true:=by decide +kernel
theorem denominatorClear2137:denominatorClear 2137 256=true:=by decide +kernel
theorem denGroup06:∀b∈([1801,1913,1993,2017,2081,2089,2113,2137]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear1801
  · exact denominatorClear1913
  · exact denominatorClear1993
  · exact denominatorClear2017
  · exact denominatorClear2081
  · exact denominatorClear2089
  · exact denominatorClear2113
  · exact denominatorClear2137
end PowerfulEuclid.CongruentFilter
