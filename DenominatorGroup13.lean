import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear4057:denominatorClear 4057 256=true:=by decide +kernel
theorem denominatorClear4073:denominatorClear 4073 256=true:=by decide +kernel
theorem denominatorClear4153:denominatorClear 4153 256=true:=by decide +kernel
theorem denominatorClear4201:denominatorClear 4201 256=true:=by decide +kernel
theorem denominatorClear4217:denominatorClear 4217 256=true:=by decide +kernel
theorem denominatorClear4241:denominatorClear 4241 256=true:=by decide +kernel
theorem denominatorClear4273:denominatorClear 4273 256=true:=by decide +kernel
theorem denominatorClear4297:denominatorClear 4297 256=true:=by decide +kernel
theorem denGroup13:∀b∈([4057,4073,4153,4201,4217,4241,4273,4297]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear4057
  · exact denominatorClear4073
  · exact denominatorClear4153
  · exact denominatorClear4201
  · exact denominatorClear4217
  · exact denominatorClear4241
  · exact denominatorClear4273
  · exact denominatorClear4297
end PowerfulEuclid.CongruentFilter
