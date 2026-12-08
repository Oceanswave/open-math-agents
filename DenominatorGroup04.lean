import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear1241:denominatorClear 1241 256=true:=by decide +kernel
theorem denominatorClear1249:denominatorClear 1249 256=true:=by decide +kernel
theorem denominatorClear1289:denominatorClear 1289 256=true:=by decide +kernel
theorem denominatorClear1321:denominatorClear 1321 256=true:=by decide +kernel
theorem denominatorClear1361:denominatorClear 1361 256=true:=by decide +kernel
theorem denominatorClear1433:denominatorClear 1433 256=true:=by decide +kernel
theorem denominatorClear1481:denominatorClear 1481 256=true:=by decide +kernel
theorem denominatorClear1489:denominatorClear 1489 256=true:=by decide +kernel
theorem denGroup04:∀b∈([1241,1249,1289,1321,1361,1433,1481,1489]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear1241
  · exact denominatorClear1249
  · exact denominatorClear1289
  · exact denominatorClear1321
  · exact denominatorClear1361
  · exact denominatorClear1433
  · exact denominatorClear1481
  · exact denominatorClear1489
end PowerfulEuclid.CongruentFilter
