import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine5209:clearLines 5209 5209=true:=by decide +kernel
theorem checkedLine5233:clearLines 5233 5233=true:=by decide +kernel
theorem checkedLine5273:clearLines 5273 5273=true:=by decide +kernel
theorem checkedLine5297:clearLines 5297 5297=true:=by decide +kernel
theorem checkedLine5321:clearLines 5321 313=true:=by decide +kernel
theorem checkedLine5393:clearLines 5393 5393=true:=by decide +kernel
theorem checkedLine5417:clearLines 5417 5417=true:=by decide +kernel
theorem checkedLine5441:clearLines 5441 5441=true:=by decide +kernel
theorem checkedLine5449:clearLines 5449 5449=true:=by decide +kernel
theorem checkedLine5521:clearLines 5521 5521=true:=by decide +kernel
theorem group13:∀bp∈([(5209,5209),(5233,5233),(5273,5273),(5297,5297),(5321,313),(5393,5393),(5417,5417),(5441,5441),(5449,5449),(5521,5521)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine5209
  · exact checkedLine5233
  · exact checkedLine5273
  · exact checkedLine5297
  · exact checkedLine5321
  · exact checkedLine5393
  · exact checkedLine5417
  · exact checkedLine5441
  · exact checkedLine5449
  · exact checkedLine5521
end PowerfulEuclid.CongruentFilter
