import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear6361:denominatorClear 6361 256=true:=by decide +kernel
theorem denominatorClear6473:denominatorClear 6473 256=true:=by decide +kernel
theorem denominatorClear6521:denominatorClear 6521 256=true:=by decide +kernel
theorem denominatorClear6529:denominatorClear 6529 256=true:=by decide +kernel
theorem denominatorClear6553:denominatorClear 6553 256=true:=by decide +kernel
theorem denominatorClear6569:denominatorClear 6569 256=true:=by decide +kernel
theorem denominatorClear6689:denominatorClear 6689 256=true:=by decide +kernel
theorem denominatorClear6737:denominatorClear 6737 256=true:=by decide +kernel
theorem denGroup20:∀b∈([6361,6473,6521,6529,6553,6569,6689,6737]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear6361
  · exact denominatorClear6473
  · exact denominatorClear6521
  · exact denominatorClear6529
  · exact denominatorClear6553
  · exact denominatorClear6569
  · exact denominatorClear6689
  · exact denominatorClear6737
end PowerfulEuclid.CongruentFilter
