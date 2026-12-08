import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine8681:clearLines 8681 8681=true:=by decide +kernel
theorem checkedLine8689:clearLines 8689 8689=true:=by decide +kernel
theorem checkedLine8713:clearLines 8713 8713=true:=by decide +kernel
theorem checkedLine8761:clearLines 8761 8761=true:=by decide +kernel
theorem checkedLine8849:clearLines 8849 8849=true:=by decide +kernel
theorem checkedLine8857:clearLines 8857 521=true:=by decide +kernel
theorem checkedLine8929:clearLines 8929 8929=true:=by decide +kernel
theorem checkedLine8969:clearLines 8969 8969=true:=by decide +kernel
theorem checkedLine9001:clearLines 9001 9001=true:=by decide +kernel
theorem checkedLine9041:clearLines 9041 9041=true:=by decide +kernel
theorem group22:∀bp∈([(8681,8681),(8689,8689),(8713,8713),(8761,8761),(8849,8849),(8857,521),(8929,8929),(8969,8969),(9001,9001),(9041,9041)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine8681
  · exact checkedLine8689
  · exact checkedLine8713
  · exact checkedLine8761
  · exact checkedLine8849
  · exact checkedLine8857
  · exact checkedLine8929
  · exact checkedLine8969
  · exact checkedLine9001
  · exact checkedLine9041
end PowerfulEuclid.CongruentFilter
