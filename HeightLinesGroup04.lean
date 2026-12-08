import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine1553:clearLines 1553 1553=true:=by decide +kernel
theorem checkedLine1601:clearLines 1601 1601=true:=by decide +kernel
theorem checkedLine1609:clearLines 1609 1609=true:=by decide +kernel
theorem checkedLine1649:clearLines 1649 97=true:=by decide +kernel
theorem checkedLine1657:clearLines 1657 1657=true:=by decide +kernel
theorem checkedLine1697:clearLines 1697 1697=true:=by decide +kernel
theorem checkedLine1721:clearLines 1721 1721=true:=by decide +kernel
theorem checkedLine1753:clearLines 1753 1753=true:=by decide +kernel
theorem checkedLine1801:clearLines 1801 1801=true:=by decide +kernel
theorem checkedLine1913:clearLines 1913 1913=true:=by decide +kernel
theorem group04:∀bp∈([(1553,1553),(1601,1601),(1609,1609),(1649,97),(1657,1657),(1697,1697),(1721,1721),(1753,1753),(1801,1801),(1913,1913)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine1553
  · exact checkedLine1601
  · exact checkedLine1609
  · exact checkedLine1649
  · exact checkedLine1657
  · exact checkedLine1697
  · exact checkedLine1721
  · exact checkedLine1753
  · exact checkedLine1801
  · exact checkedLine1913
end PowerfulEuclid.CongruentFilter
