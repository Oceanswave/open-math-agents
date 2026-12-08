import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine1993:clearLines 1993 1993=true:=by decide +kernel
theorem checkedLine2017:clearLines 2017 2017=true:=by decide +kernel
theorem checkedLine2081:clearLines 2081 2081=true:=by decide +kernel
theorem checkedLine2089:clearLines 2089 2089=true:=by decide +kernel
theorem checkedLine2113:clearLines 2113 2113=true:=by decide +kernel
theorem checkedLine2137:clearLines 2137 2137=true:=by decide +kernel
theorem checkedLine2153:clearLines 2153 2153=true:=by decide +kernel
theorem checkedLine2161:clearLines 2161 2161=true:=by decide +kernel
theorem checkedLine2273:clearLines 2273 2273=true:=by decide +kernel
theorem checkedLine2281:clearLines 2281 2281=true:=by decide +kernel
theorem group05:∀bp∈([(1993,1993),(2017,2017),(2081,2081),(2089,2089),(2113,2113),(2137,2137),(2153,2153),(2161,2161),(2273,2273),(2281,2281)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine1993
  · exact checkedLine2017
  · exact checkedLine2081
  · exact checkedLine2089
  · exact checkedLine2113
  · exact checkedLine2137
  · exact checkedLine2153
  · exact checkedLine2161
  · exact checkedLine2273
  · exact checkedLine2281
end PowerfulEuclid.CongruentFilter
