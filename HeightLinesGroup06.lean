import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine2297:clearLines 2297 2297=true:=by decide +kernel
theorem checkedLine2377:clearLines 2377 2377=true:=by decide +kernel
theorem checkedLine2393:clearLines 2393 2393=true:=by decide +kernel
theorem checkedLine2441:clearLines 2441 2441=true:=by decide +kernel
theorem checkedLine2473:clearLines 2473 2473=true:=by decide +kernel
theorem checkedLine2521:clearLines 2521 2521=true:=by decide +kernel
theorem checkedLine2593:clearLines 2593 2593=true:=by decide +kernel
theorem checkedLine2609:clearLines 2609 2609=true:=by decide +kernel
theorem checkedLine2617:clearLines 2617 2617=true:=by decide +kernel
theorem checkedLine2633:clearLines 2633 2633=true:=by decide +kernel
theorem group06:∀bp∈([(2297,2297),(2377,2377),(2393,2393),(2441,2441),(2473,2473),(2521,2521),(2593,2593),(2609,2609),(2617,2617),(2633,2633)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine2297
  · exact checkedLine2377
  · exact checkedLine2393
  · exact checkedLine2441
  · exact checkedLine2473
  · exact checkedLine2521
  · exact checkedLine2593
  · exact checkedLine2609
  · exact checkedLine2617
  · exact checkedLine2633
end PowerfulEuclid.CongruentFilter
