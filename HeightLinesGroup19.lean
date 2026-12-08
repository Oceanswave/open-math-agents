import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
theorem checkedLine7561:clearLines 7561 7561=true:=by decide +kernel
theorem checkedLine7577:clearLines 7577 7577=true:=by decide +kernel
theorem checkedLine7649:clearLines 7649 7649=true:=by decide +kernel
theorem checkedLine7673:clearLines 7673 7673=true:=by decide +kernel
theorem checkedLine7681:clearLines 7681 7681=true:=by decide +kernel
theorem checkedLine7753:clearLines 7753 7753=true:=by decide +kernel
theorem checkedLine7793:clearLines 7793 7793=true:=by decide +kernel
theorem checkedLine7817:clearLines 7817 7817=true:=by decide +kernel
theorem checkedLine7841:clearLines 7841 7841=true:=by decide +kernel
theorem checkedLine7873:clearLines 7873 7873=true:=by decide +kernel
theorem group19:∀bp∈([(7561,7561),(7577,7577),(7649,7649),(7673,7673),(7681,7681),(7753,7753),(7793,7793),(7817,7817),(7841,7841),(7873,7873)]:List (ℕ×ℕ)),clearLines bp.1 bp.2=true:=by
  intro bp hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedLine7561
  · exact checkedLine7577
  · exact checkedLine7649
  · exact checkedLine7673
  · exact checkedLine7681
  · exact checkedLine7753
  · exact checkedLine7793
  · exact checkedLine7817
  · exact checkedLine7841
  · exact checkedLine7873
end PowerfulEuclid.CongruentFilter
