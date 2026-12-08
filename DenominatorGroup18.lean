import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear5737:denominatorClear 5737 256=true:=by decide +kernel
theorem denominatorClear5801:denominatorClear 5801 256=true:=by decide +kernel
theorem denominatorClear5849:denominatorClear 5849 256=true:=by decide +kernel
theorem denominatorClear5857:denominatorClear 5857 256=true:=by decide +kernel
theorem denominatorClear5881:denominatorClear 5881 256=true:=by decide +kernel
theorem denominatorClear5897:denominatorClear 5897 256=true:=by decide +kernel
theorem denominatorClear5953:denominatorClear 5953 256=true:=by decide +kernel
theorem denominatorClear6001:denominatorClear 6001 256=true:=by decide +kernel
theorem denGroup18:∀b∈([5737,5801,5849,5857,5881,5897,5953,6001]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear5737
  · exact denominatorClear5801
  · exact denominatorClear5849
  · exact denominatorClear5857
  · exact denominatorClear5881
  · exact denominatorClear5897
  · exact denominatorClear5953
  · exact denominatorClear6001
end PowerfulEuclid.CongruentFilter
