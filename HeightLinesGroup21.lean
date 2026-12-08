import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine8297:clearLines 8297 8297=true:=by decide +kernel
theorem checkedLine8329:clearLines 8329 8329=true:=by decide +kernel
theorem checkedLine8353:clearLines 8353 8353=true:=by decide +kernel
theorem checkedLine8369:clearLines 8369 8369=true:=by decide +kernel
theorem checkedLine8377:clearLines 8377 8377=true:=by decide +kernel
theorem checkedLine8513:clearLines 8513 8513=true:=by decide +kernel
theorem checkedLine8521:clearLines 8521 8521=true:=by decide +kernel
theorem checkedLine8537:clearLines 8537 8537=true:=by decide +kernel
theorem checkedLine8609:clearLines 8609 8609=true:=by decide +kernel
theorem checkedLine8641:clearLines 8641 8641=true:=by decide +kernel
theorem group21:∀bp∈([(8297,8297),(8329,8329),(8353,8353),(8369,8369),(8377,8377),(8513,8513),(8521,8521),(8537,8537),(8609,8609),(8641,8641)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine8297
  · exact checkedLine8329
  · exact checkedLine8353
  · exact checkedLine8369
  · exact checkedLine8377
  · exact checkedLine8513
  · exact checkedLine8521
  · exact checkedLine8537
  · exact checkedLine8609
  · exact checkedLine8641
end PowerfulEuclid.CongruentFilter
