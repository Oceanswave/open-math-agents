import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine4729:clearLines 4729 4729=true:=by decide +kernel
theorem checkedLine4793:clearLines 4793 4793=true:=by decide +kernel
theorem checkedLine4801:clearLines 4801 4801=true:=by decide +kernel
theorem checkedLine4889:clearLines 4889 4889=true:=by decide +kernel
theorem checkedLine4937:clearLines 4937 4937=true:=by decide +kernel
theorem checkedLine4969:clearLines 4969 4969=true:=by decide +kernel
theorem checkedLine5009:clearLines 5009 5009=true:=by decide +kernel
theorem checkedLine5081:clearLines 5081 5081=true:=by decide +kernel
theorem checkedLine5113:clearLines 5113 5113=true:=by decide +kernel
theorem checkedLine5153:clearLines 5153 5153=true:=by decide +kernel
theorem group12:∀bp∈([(4729,4729),(4793,4793),(4801,4801),(4889,4889),(4937,4937),(4969,4969),(5009,5009),(5081,5081),(5113,5113),(5153,5153)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine4729
  · exact checkedLine4793
  · exact checkedLine4801
  · exact checkedLine4889
  · exact checkedLine4937
  · exact checkedLine4969
  · exact checkedLine5009
  · exact checkedLine5081
  · exact checkedLine5113
  · exact checkedLine5153
end PowerfulEuclid.CongruentFilter
