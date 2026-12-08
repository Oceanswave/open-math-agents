import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine7913:clearLines 7913 193=true:=by decide +kernel
theorem checkedLine7937:clearLines 7937 7937=true:=by decide +kernel
theorem checkedLine7993:clearLines 7993 7993=true:=by decide +kernel
theorem checkedLine8009:clearLines 8009 8009=true:=by decide +kernel
theorem checkedLine8089:clearLines 8089 8089=true:=by decide +kernel
theorem checkedLine8161:clearLines 8161 8161=true:=by decide +kernel
theorem checkedLine8209:clearLines 8209 8209=true:=by decide +kernel
theorem checkedLine8233:clearLines 8233 8233=true:=by decide +kernel
theorem checkedLine8249:clearLines 8249 113=true:=by decide +kernel
theorem checkedLine8273:clearLines 8273 8273=true:=by decide +kernel
theorem group20:∀bp∈([(7913,193),(7937,7937),(7993,7993),(8009,8009),(8089,8089),(8161,8161),(8209,8209),(8233,8233),(8249,113),(8273,8273)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine7913
  · exact checkedLine7937
  · exact checkedLine7993
  · exact checkedLine8009
  · exact checkedLine8089
  · exact checkedLine8161
  · exact checkedLine8209
  · exact checkedLine8233
  · exact checkedLine8249
  · exact checkedLine8273
end PowerfulEuclid.CongruentFilter
