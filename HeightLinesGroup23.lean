import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine9049:clearLines 9049 9049=true:=by decide +kernel
theorem checkedLine9137:clearLines 9137 9137=true:=by decide +kernel
theorem checkedLine9161:clearLines 9161 9161=true:=by decide +kernel
theorem checkedLine9209:clearLines 9209 9209=true:=by decide +kernel
theorem checkedLine9241:clearLines 9241 9241=true:=by decide +kernel
theorem checkedLine9257:clearLines 9257 9257=true:=by decide +kernel
theorem checkedLine9337:clearLines 9337 9337=true:=by decide +kernel
theorem checkedLine9377:clearLines 9377 9377=true:=by decide +kernel
theorem checkedLine9433:clearLines 9433 9433=true:=by decide +kernel
theorem checkedLine9473:clearLines 9473 9473=true:=by decide +kernel
theorem group23:∀bp∈([(9049,9049),(9137,9137),(9161,9161),(9209,9209),(9241,9241),(9257,9257),(9337,9337),(9377,9377),(9433,9433),(9473,9473)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine9049
  · exact checkedLine9137
  · exact checkedLine9161
  · exact checkedLine9209
  · exact checkedLine9241
  · exact checkedLine9257
  · exact checkedLine9337
  · exact checkedLine9377
  · exact checkedLine9433
  · exact checkedLine9473
end PowerfulEuclid.CongruentFilter
