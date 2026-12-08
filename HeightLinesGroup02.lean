import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine809:clearLines 809 809=true:=by decide +kernel
theorem checkedLine857:clearLines 857 857=true:=by decide +kernel
theorem checkedLine937:clearLines 937 937=true:=by decide +kernel
theorem checkedLine953:clearLines 953 953=true:=by decide +kernel
theorem checkedLine977:clearLines 977 977=true:=by decide +kernel
theorem checkedLine1009:clearLines 1009 1009=true:=by decide +kernel
theorem checkedLine1033:clearLines 1033 1033=true:=by decide +kernel
theorem checkedLine1049:clearLines 1049 1049=true:=by decide +kernel
theorem checkedLine1097:clearLines 1097 1097=true:=by decide +kernel
theorem checkedLine1129:clearLines 1129 1129=true:=by decide +kernel
theorem group02:∀bp∈([(809,809),(857,857),(937,937),(953,953),(977,977),(1009,1009),(1033,1033),(1049,1049),(1097,1097),(1129,1129)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine809
  · exact checkedLine857
  · exact checkedLine937
  · exact checkedLine953
  · exact checkedLine977
  · exact checkedLine1009
  · exact checkedLine1033
  · exact checkedLine1049
  · exact checkedLine1097
  · exact checkedLine1129
end PowerfulEuclid.CongruentFilter
