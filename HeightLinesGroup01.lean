import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine409:clearLines 409 409=true:=by decide +kernel
theorem checkedLine449:clearLines 449 449=true:=by decide +kernel
theorem checkedLine457:clearLines 457 457=true:=by decide +kernel
theorem checkedLine521:clearLines 521 521=true:=by decide +kernel
theorem checkedLine569:clearLines 569 569=true:=by decide +kernel
theorem checkedLine601:clearLines 601 601=true:=by decide +kernel
theorem checkedLine617:clearLines 617 617=true:=by decide +kernel
theorem checkedLine697:clearLines 697 41=true:=by decide +kernel
theorem checkedLine761:clearLines 761 761=true:=by decide +kernel
theorem checkedLine769:clearLines 769 769=true:=by decide +kernel
theorem group01:∀bp∈([(409,409),(449,449),(457,457),(521,521),(569,569),(601,601),(617,617),(697,41),(761,761),(769,769)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine409
  · exact checkedLine449
  · exact checkedLine457
  · exact checkedLine521
  · exact checkedLine569
  · exact checkedLine601
  · exact checkedLine617
  · exact checkedLine697
  · exact checkedLine761
  · exact checkedLine769
end PowerfulEuclid.CongruentFilter
