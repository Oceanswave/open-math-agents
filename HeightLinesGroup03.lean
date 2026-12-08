import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine1193:clearLines 1193 1193=true:=by decide +kernel
theorem checkedLine1201:clearLines 1201 1201=true:=by decide +kernel
theorem checkedLine1241:clearLines 1241 73=true:=by decide +kernel
theorem checkedLine1249:clearLines 1249 1249=true:=by decide +kernel
theorem checkedLine1289:clearLines 1289 1289=true:=by decide +kernel
theorem checkedLine1321:clearLines 1321 1321=true:=by decide +kernel
theorem checkedLine1361:clearLines 1361 1361=true:=by decide +kernel
theorem checkedLine1433:clearLines 1433 1433=true:=by decide +kernel
theorem checkedLine1481:clearLines 1481 1481=true:=by decide +kernel
theorem checkedLine1489:clearLines 1489 1489=true:=by decide +kernel
theorem group03:∀bp∈([(1193,1193),(1201,1201),(1241,73),(1249,1249),(1289,1289),(1321,1321),(1361,1361),(1433,1433),(1481,1481),(1489,1489)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine1193
  · exact checkedLine1201
  · exact checkedLine1241
  · exact checkedLine1249
  · exact checkedLine1289
  · exact checkedLine1321
  · exact checkedLine1361
  · exact checkedLine1433
  · exact checkedLine1481
  · exact checkedLine1489
end PowerfulEuclid.CongruentFilter
