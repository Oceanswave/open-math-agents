import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear7649:denominatorClear 7649 256=true:=by decide +kernel
theorem denominatorClear7673:denominatorClear 7673 256=true:=by decide +kernel
theorem denominatorClear7681:denominatorClear 7681 256=true:=by decide +kernel
theorem denominatorClear7753:denominatorClear 7753 256=true:=by decide +kernel
theorem denominatorClear7793:denominatorClear 7793 256=true:=by decide +kernel
theorem denominatorClear7817:denominatorClear 7817 256=true:=by decide +kernel
theorem denominatorClear7841:denominatorClear 7841 256=true:=by decide +kernel
theorem denominatorClear7873:denominatorClear 7873 256=true:=by decide +kernel
theorem denGroup24:∀b∈([7649,7673,7681,7753,7793,7817,7841,7873]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear7649
  · exact denominatorClear7673
  · exact denominatorClear7681
  · exact denominatorClear7753
  · exact denominatorClear7793
  · exact denominatorClear7817
  · exact denominatorClear7841
  · exact denominatorClear7873
end PowerfulEuclid.CongruentFilter
