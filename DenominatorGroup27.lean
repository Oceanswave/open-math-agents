import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear8521:denominatorClear 8521 256=true:=by decide +kernel
theorem denominatorClear8537:denominatorClear 8537 256=true:=by decide +kernel
theorem denominatorClear8609:denominatorClear 8609 256=true:=by decide +kernel
theorem denominatorClear8641:denominatorClear 8641 256=true:=by decide +kernel
theorem denominatorClear8681:denominatorClear 8681 256=true:=by decide +kernel
theorem denominatorClear8689:denominatorClear 8689 256=true:=by decide +kernel
theorem denominatorClear8713:denominatorClear 8713 256=true:=by decide +kernel
theorem denominatorClear8761:denominatorClear 8761 256=true:=by decide +kernel
theorem denGroup27:∀b∈([8521,8537,8609,8641,8681,8689,8713,8761]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear8521
  · exact denominatorClear8537
  · exact denominatorClear8609
  · exact denominatorClear8641
  · exact denominatorClear8681
  · exact denominatorClear8689
  · exact denominatorClear8713
  · exact denominatorClear8761
end PowerfulEuclid.CongruentFilter
