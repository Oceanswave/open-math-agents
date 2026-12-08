import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear1553:denominatorClear 1553 256=true:=by decide +kernel
theorem denominatorClear1601:denominatorClear 1601 256=true:=by decide +kernel
theorem denominatorClear1609:denominatorClear 1609 256=true:=by decide +kernel
theorem denominatorClear1649:denominatorClear 1649 256=true:=by decide +kernel
theorem denominatorClear1657:denominatorClear 1657 256=true:=by decide +kernel
theorem denominatorClear1697:denominatorClear 1697 256=true:=by decide +kernel
theorem denominatorClear1721:denominatorClear 1721 256=true:=by decide +kernel
theorem denominatorClear1753:denominatorClear 1753 256=true:=by decide +kernel
theorem denGroup05:∀b∈([1553,1601,1609,1649,1657,1697,1721,1753]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear1553
  · exact denominatorClear1601
  · exact denominatorClear1609
  · exact denominatorClear1649
  · exact denominatorClear1657
  · exact denominatorClear1697
  · exact denominatorClear1721
  · exact denominatorClear1753
end PowerfulEuclid.CongruentFilter
