import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine2689:clearLines 2689 2689=true:=by decide +kernel
theorem checkedLine2713:clearLines 2713 2713=true:=by decide +kernel
theorem checkedLine2729:clearLines 2729 2729=true:=by decide +kernel
theorem checkedLine2777:clearLines 2777 2777=true:=by decide +kernel
theorem checkedLine2857:clearLines 2857 2857=true:=by decide +kernel
theorem checkedLine2953:clearLines 2953 2953=true:=by decide +kernel
theorem checkedLine2969:clearLines 2969 2969=true:=by decide +kernel
theorem checkedLine3001:clearLines 3001 3001=true:=by decide +kernel
theorem checkedLine3041:clearLines 3041 3041=true:=by decide +kernel
theorem checkedLine3049:clearLines 3049 3049=true:=by decide +kernel
theorem group07:∀bp∈([(2689,2689),(2713,2713),(2729,2729),(2777,2777),(2857,2857),(2953,2953),(2969,2969),(3001,3001),(3041,3041),(3049,3049)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine2689
  · exact checkedLine2713
  · exact checkedLine2729
  · exact checkedLine2777
  · exact checkedLine2857
  · exact checkedLine2953
  · exact checkedLine2969
  · exact checkedLine3001
  · exact checkedLine3041
  · exact checkedLine3049
end PowerfulEuclid.CongruentFilter
