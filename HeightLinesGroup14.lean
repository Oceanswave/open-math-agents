import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine5569:clearLines 5569 5569=true:=by decide +kernel
theorem checkedLine5641:clearLines 5641 5641=true:=by decide +kernel
theorem checkedLine5657:clearLines 5657 5657=true:=by decide +kernel
theorem checkedLine5689:clearLines 5689 5689=true:=by decide +kernel
theorem checkedLine5737:clearLines 5737 5737=true:=by decide +kernel
theorem checkedLine5801:clearLines 5801 5801=true:=by decide +kernel
theorem checkedLine5849:clearLines 5849 5849=true:=by decide +kernel
theorem checkedLine5857:clearLines 5857 5857=true:=by decide +kernel
theorem checkedLine5881:clearLines 5881 5881=true:=by decide +kernel
theorem checkedLine5897:clearLines 5897 5897=true:=by decide +kernel
theorem group14:∀bp∈([(5569,5569),(5641,5641),(5657,5657),(5689,5689),(5737,5737),(5801,5801),(5849,5849),(5857,5857),(5881,5881),(5897,5897)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine5569
  · exact checkedLine5641
  · exact checkedLine5657
  · exact checkedLine5689
  · exact checkedLine5737
  · exact checkedLine5801
  · exact checkedLine5849
  · exact checkedLine5857
  · exact checkedLine5881
  · exact checkedLine5897
end PowerfulEuclid.CongruentFilter
