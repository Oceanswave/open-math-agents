import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear6073:denominatorClear 6073 256=true:=by decide +kernel
theorem denominatorClear6089:denominatorClear 6089 256=true:=by decide +kernel
theorem denominatorClear6113:denominatorClear 6113 256=true:=by decide +kernel
theorem denominatorClear6121:denominatorClear 6121 256=true:=by decide +kernel
theorem denominatorClear6217:denominatorClear 6217 256=true:=by decide +kernel
theorem denominatorClear6257:denominatorClear 6257 256=true:=by decide +kernel
theorem denominatorClear6329:denominatorClear 6329 256=true:=by decide +kernel
theorem denominatorClear6337:denominatorClear 6337 256=true:=by decide +kernel
theorem denGroup19:∀b∈([6073,6089,6113,6121,6217,6257,6329,6337]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear6073
  · exact denominatorClear6089
  · exact denominatorClear6113
  · exact denominatorClear6121
  · exact denominatorClear6217
  · exact denominatorClear6257
  · exact denominatorClear6329
  · exact denominatorClear6337
end PowerfulEuclid.CongruentFilter
