import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine4273:clearLines 4273 4273=true:=by decide +kernel
theorem checkedLine4297:clearLines 4297 4297=true:=by decide +kernel
theorem checkedLine4337:clearLines 4337 4337=true:=by decide +kernel
theorem checkedLine4409:clearLines 4409 4409=true:=by decide +kernel
theorem checkedLine4441:clearLines 4441 4441=true:=by decide +kernel
theorem checkedLine4457:clearLines 4457 4457=true:=by decide +kernel
theorem checkedLine4513:clearLines 4513 4513=true:=by decide +kernel
theorem checkedLine4649:clearLines 4649 4649=true:=by decide +kernel
theorem checkedLine4657:clearLines 4657 4657=true:=by decide +kernel
theorem checkedLine4673:clearLines 4673 4673=true:=by decide +kernel
theorem group11:∀bp∈([(4273,4273),(4297,4297),(4337,4337),(4409,4409),(4441,4441),(4457,4457),(4513,4513),(4649,4649),(4657,4657),(4673,4673)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine4273
  · exact checkedLine4297
  · exact checkedLine4337
  · exact checkedLine4409
  · exact checkedLine4441
  · exact checkedLine4457
  · exact checkedLine4513
  · exact checkedLine4649
  · exact checkedLine4657
  · exact checkedLine4673
end PowerfulEuclid.CongruentFilter
