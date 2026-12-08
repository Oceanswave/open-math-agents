import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine9929:clearLines 9929 9929=true:=by decide +kernel
theorem group25:∀bp∈([(9929,9929)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact checkedLine9929
end PowerfulEuclid.CongruentFilter
