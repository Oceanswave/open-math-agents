import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine6833:clearLines 6833 6833=true:=by decide +kernel
theorem checkedLine6841:clearLines 6841 6841=true:=by decide +kernel
theorem checkedLine6857:clearLines 6857 6857=true:=by decide +kernel
theorem checkedLine6953:clearLines 6953 409=true:=by decide +kernel
theorem checkedLine6961:clearLines 6961 6961=true:=by decide +kernel
theorem checkedLine6977:clearLines 6977 6977=true:=by decide +kernel
theorem checkedLine7001:clearLines 7001 7001=true:=by decide +kernel
theorem checkedLine7121:clearLines 7121 7121=true:=by decide +kernel
theorem checkedLine7129:clearLines 7129 7129=true:=by decide +kernel
theorem checkedLine7177:clearLines 7177 7177=true:=by decide +kernel
theorem group17:∀bp∈([(6833,6833),(6841,6841),(6857,6857),(6953,409),(6961,6961),(6977,6977),(7001,7001),(7121,7121),(7129,7129),(7177,7177)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine6833
  · exact checkedLine6841
  · exact checkedLine6857
  · exact checkedLine6953
  · exact checkedLine6961
  · exact checkedLine6977
  · exact checkedLine7001
  · exact checkedLine7121
  · exact checkedLine7129
  · exact checkedLine7177
end PowerfulEuclid.CongruentFilter
