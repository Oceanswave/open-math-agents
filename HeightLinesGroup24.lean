import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine9497:clearLines 9497 9497=true:=by decide +kernel
theorem checkedLine9521:clearLines 9521 9521=true:=by decide +kernel
theorem checkedLine9601:clearLines 9601 9601=true:=by decide +kernel
theorem checkedLine9673:clearLines 9673 569=true:=by decide +kernel
theorem checkedLine9689:clearLines 9689 9689=true:=by decide +kernel
theorem checkedLine9697:clearLines 9697 9697=true:=by decide +kernel
theorem checkedLine9721:clearLines 9721 9721=true:=by decide +kernel
theorem checkedLine9769:clearLines 9769 9769=true:=by decide +kernel
theorem checkedLine9817:clearLines 9817 9817=true:=by decide +kernel
theorem checkedLine9833:clearLines 9833 9833=true:=by decide +kernel
theorem group24:∀bp∈([(9497,9497),(9521,9521),(9601,9601),(9673,569),(9689,9689),(9697,9697),(9721,9721),(9769,9769),(9817,9817),(9833,9833)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine9497
  · exact checkedLine9521
  · exact checkedLine9601
  · exact checkedLine9673
  · exact checkedLine9689
  · exact checkedLine9697
  · exact checkedLine9721
  · exact checkedLine9769
  · exact checkedLine9817
  · exact checkedLine9833
end PowerfulEuclid.CongruentFilter
