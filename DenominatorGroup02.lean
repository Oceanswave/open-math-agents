import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear617:denominatorClear 617 256=true:=by decide +kernel
theorem denominatorClear697:denominatorClear 697 256=true:=by decide +kernel
theorem denominatorClear761:denominatorClear 761 256=true:=by decide +kernel
theorem denominatorClear769:denominatorClear 769 256=true:=by decide +kernel
theorem denominatorClear809:denominatorClear 809 256=true:=by decide +kernel
theorem denominatorClear857:denominatorClear 857 256=true:=by decide +kernel
theorem denominatorClear937:denominatorClear 937 256=true:=by decide +kernel
theorem denominatorClear953:denominatorClear 953 256=true:=by decide +kernel
theorem denGroup02:∀b∈([617,697,761,769,809,857,937,953]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear617
  · exact denominatorClear697
  · exact denominatorClear761
  · exact denominatorClear769
  · exact denominatorClear809
  · exact denominatorClear857
  · exact denominatorClear937
  · exact denominatorClear953
end PowerfulEuclid.CongruentFilter
