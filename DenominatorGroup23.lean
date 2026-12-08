import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear7393:denominatorClear 7393 256=true:=by decide +kernel
theorem denominatorClear7417:denominatorClear 7417 256=true:=by decide +kernel
theorem denominatorClear7433:denominatorClear 7433 256=true:=by decide +kernel
theorem denominatorClear7457:denominatorClear 7457 256=true:=by decide +kernel
theorem denominatorClear7481:denominatorClear 7481 256=true:=by decide +kernel
theorem denominatorClear7529:denominatorClear 7529 256=true:=by decide +kernel
theorem denominatorClear7561:denominatorClear 7561 256=true:=by decide +kernel
theorem denominatorClear7577:denominatorClear 7577 256=true:=by decide +kernel
theorem denGroup23:∀b∈([7393,7417,7433,7457,7481,7529,7561,7577]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear7393
  · exact denominatorClear7417
  · exact denominatorClear7433
  · exact denominatorClear7457
  · exact denominatorClear7481
  · exact denominatorClear7529
  · exact denominatorClear7561
  · exact denominatorClear7577
end PowerfulEuclid.CongruentFilter
