import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine6361:clearLines 6361 6361=true:=by decide +kernel
theorem checkedLine6473:clearLines 6473 6473=true:=by decide +kernel
theorem checkedLine6521:clearLines 6521 6521=true:=by decide +kernel
theorem checkedLine6529:clearLines 6529 6529=true:=by decide +kernel
theorem checkedLine6553:clearLines 6553 6553=true:=by decide +kernel
theorem checkedLine6569:clearLines 6569 6569=true:=by decide +kernel
theorem checkedLine6689:clearLines 6689 6689=true:=by decide +kernel
theorem checkedLine6737:clearLines 6737 6737=true:=by decide +kernel
theorem checkedLine6761:clearLines 6761 6761=true:=by decide +kernel
theorem checkedLine6793:clearLines 6793 6793=true:=by decide +kernel
theorem group16:∀bp∈([(6361,6361),(6473,6473),(6521,6521),(6529,6529),(6553,6553),(6569,6569),(6689,6689),(6737,6737),(6761,6761),(6793,6793)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine6361
  · exact checkedLine6473
  · exact checkedLine6521
  · exact checkedLine6529
  · exact checkedLine6553
  · exact checkedLine6569
  · exact checkedLine6689
  · exact checkedLine6737
  · exact checkedLine6761
  · exact checkedLine6793
end PowerfulEuclid.CongruentFilter
