import HypotenuseDenominatorBound
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 140000
set_option maxHeartbeats 4000000
theorem denominatorClear6761:denominatorClear 6761 256=true:=by decide +kernel
theorem denominatorClear6793:denominatorClear 6793 256=true:=by decide +kernel
theorem denominatorClear6833:denominatorClear 6833 256=true:=by decide +kernel
theorem denominatorClear6841:denominatorClear 6841 256=true:=by decide +kernel
theorem denominatorClear6857:denominatorClear 6857 256=true:=by decide +kernel
theorem denominatorClear6953:denominatorClear 6953 256=true:=by decide +kernel
theorem denominatorClear6961:denominatorClear 6961 256=true:=by decide +kernel
theorem denominatorClear6977:denominatorClear 6977 256=true:=by decide +kernel
theorem denGroup21:∀b∈([6761,6793,6833,6841,6857,6953,6961,6977]:List ℕ),denominatorClear b 256=true:=by
  intro b hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact denominatorClear6761
  · exact denominatorClear6793
  · exact denominatorClear6833
  · exact denominatorClear6841
  · exact denominatorClear6857
  · exact denominatorClear6953
  · exact denominatorClear6961
  · exact denominatorClear6977
end PowerfulEuclid.CongruentFilter
