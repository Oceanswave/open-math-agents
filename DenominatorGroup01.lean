import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear353:denominatorClear 353 256=true:=by decide +kernel
theorem denominatorClear401:denominatorClear 401 256=true:=by decide +kernel
theorem denominatorClear409:denominatorClear 409 256=true:=by decide +kernel
theorem denominatorClear449:denominatorClear 449 256=true:=by decide +kernel
theorem denominatorClear457:denominatorClear 457 256=true:=by decide +kernel
theorem denominatorClear521:denominatorClear 521 256=true:=by decide +kernel
theorem denominatorClear569:denominatorClear 569 256=true:=by decide +kernel
theorem denominatorClear601:denominatorClear 601 256=true:=by decide +kernel
theorem denGroup01:∀b∈([353,401,409,449,457,521,569,601]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear353
  · exact denominatorClear401
  · exact denominatorClear409
  · exact denominatorClear449
  · exact denominatorClear457
  · exact denominatorClear521
  · exact denominatorClear569
  · exact denominatorClear601
end PowerfulEuclid.CongruentFilter
