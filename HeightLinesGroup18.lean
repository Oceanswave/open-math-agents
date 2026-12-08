import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine7193:clearLines 7193 7193=true:=by decide +kernel
theorem checkedLine7297:clearLines 7297 7297=true:=by decide +kernel
theorem checkedLine7321:clearLines 7321 7321=true:=by decide +kernel
theorem checkedLine7369:clearLines 7369 7369=true:=by decide +kernel
theorem checkedLine7393:clearLines 7393 7393=true:=by decide +kernel
theorem checkedLine7417:clearLines 7417 7417=true:=by decide +kernel
theorem checkedLine7433:clearLines 7433 7433=true:=by decide +kernel
theorem checkedLine7457:clearLines 7457 7457=true:=by decide +kernel
theorem checkedLine7481:clearLines 7481 7481=true:=by decide +kernel
theorem checkedLine7529:clearLines 7529 7529=true:=by decide +kernel
theorem group18:∀bp∈([(7193,7193),(7297,7297),(7321,7321),(7369,7369),(7393,7393),(7417,7417),(7433,7433),(7457,7457),(7481,7481),(7529,7529)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine7193
  · exact checkedLine7297
  · exact checkedLine7321
  · exact checkedLine7369
  · exact checkedLine7393
  · exact checkedLine7417
  · exact checkedLine7433
  · exact checkedLine7457
  · exact checkedLine7481
  · exact checkedLine7529
end PowerfulEuclid.CongruentFilter
