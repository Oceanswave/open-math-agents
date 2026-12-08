import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine3929:clearLines 3929 3929=true:=by decide +kernel
theorem checkedLine3961:clearLines 3961 233=true:=by decide +kernel
theorem checkedLine3977:clearLines 3977 97=true:=by decide +kernel
theorem checkedLine4049:clearLines 4049 4049=true:=by decide +kernel
theorem checkedLine4057:clearLines 4057 4057=true:=by decide +kernel
theorem checkedLine4073:clearLines 4073 4073=true:=by decide +kernel
theorem checkedLine4153:clearLines 4153 4153=true:=by decide +kernel
theorem checkedLine4201:clearLines 4201 4201=true:=by decide +kernel
theorem checkedLine4217:clearLines 4217 4217=true:=by decide +kernel
theorem checkedLine4241:clearLines 4241 4241=true:=by decide +kernel
theorem group10:∀bp∈([(3929,3929),(3961,233),(3977,97),(4049,4049),(4057,4057),(4073,4073),(4153,4153),(4201,4201),(4217,4217),(4241,4241)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine3929
  · exact checkedLine3961
  · exact checkedLine3977
  · exact checkedLine4049
  · exact checkedLine4057
  · exact checkedLine4073
  · exact checkedLine4153
  · exact checkedLine4201
  · exact checkedLine4217
  · exact checkedLine4241
end PowerfulEuclid.CongruentFilter
