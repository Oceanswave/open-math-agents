import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear2473:denominatorClear 2473 256=true:=by decide +kernel
theorem denominatorClear2521:denominatorClear 2521 256=true:=by decide +kernel
theorem denominatorClear2593:denominatorClear 2593 256=true:=by decide +kernel
theorem denominatorClear2609:denominatorClear 2609 256=true:=by decide +kernel
theorem denominatorClear2617:denominatorClear 2617 256=true:=by decide +kernel
theorem denominatorClear2633:denominatorClear 2633 256=true:=by decide +kernel
theorem denominatorClear2689:denominatorClear 2689 256=true:=by decide +kernel
theorem denominatorClear2713:denominatorClear 2713 256=true:=by decide +kernel
theorem denGroup08:∀b∈([2473,2521,2593,2609,2617,2633,2689,2713]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear2473
  · exact denominatorClear2521
  · exact denominatorClear2593
  · exact denominatorClear2609
  · exact denominatorClear2617
  · exact denominatorClear2633
  · exact denominatorClear2689
  · exact denominatorClear2713
end PowerfulEuclid.CongruentFilter
