import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine5953:clearLines 5953 5953=true:=by decide +kernel
theorem checkedLine6001:clearLines 6001 353=true:=by decide +kernel
theorem checkedLine6073:clearLines 6073 6073=true:=by decide +kernel
theorem checkedLine6089:clearLines 6089 6089=true:=by decide +kernel
theorem checkedLine6113:clearLines 6113 6113=true:=by decide +kernel
theorem checkedLine6121:clearLines 6121 6121=true:=by decide +kernel
theorem checkedLine6217:clearLines 6217 6217=true:=by decide +kernel
theorem checkedLine6257:clearLines 6257 6257=true:=by decide +kernel
theorem checkedLine6329:clearLines 6329 6329=true:=by decide +kernel
theorem checkedLine6337:clearLines 6337 6337=true:=by decide +kernel
theorem group15:∀bp∈([(5953,5953),(6001,353),(6073,6073),(6089,6089),(6113,6113),(6121,6121),(6217,6217),(6257,6257),(6329,6329),(6337,6337)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine5953
  · exact checkedLine6001
  · exact checkedLine6073
  · exact checkedLine6089
  · exact checkedLine6113
  · exact checkedLine6121
  · exact checkedLine6217
  · exact checkedLine6257
  · exact checkedLine6329
  · exact checkedLine6337
end PowerfulEuclid.CongruentFilter
