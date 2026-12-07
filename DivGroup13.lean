import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no16583993 : ExcludesDivisor 16583993 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr16583993 ?_
  · simp
  · decide +kernel
theorem no20106257 : ExcludesDivisor 20106257 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr20106257 ?_
  · simp
  · decide +kernel
theorem no28324873 : ExcludesDivisor 28324873 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr28324873 ?_
  · simp
  · decide +kernel
theorem no34195313 : ExcludesDivisor 34195313 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr34195313 ?_
  · simp
  · decide +kernel
theorem no35369401 : ExcludesDivisor 35369401 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr35369401 ?_
  · simp
  · decide +kernel
theorem no37717577 : ExcludesDivisor 37717577 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr37717577 ?_
  · simp
  · decide +kernel
theorem no41239841 : ExcludesDivisor 41239841 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr41239841 ?_
  · simp
  · decide +kernel
theorem no45936193 : ExcludesDivisor 45936193 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr45936193 ?_
  · simp
  · decide +kernel
theorem no49458457 : ExcludesDivisor 49458457 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr49458457 ?_
  · simp
  · decide +kernel
theorem no51806633 : ExcludesDivisor 51806633 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr51806633 ?_
  · simp
  · decide +kernel
theorem no58851161 : ExcludesDivisor 58851161 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr58851161 ?_
  · simp
  · decide +kernel
theorem no60025249 : ExcludesDivisor 60025249 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr60025249 ?_
  · simp
  · decide +kernel
theorem no63547513 : ExcludesDivisor 63547513 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr63547513 ?_
  · simp
  · decide +kernel
theorem no23422753 : ExcludesDivisor 23422753 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr23422753 ?_
  · simp
  · decide +kernel
theorem no32997017 : ExcludesDivisor 32997017 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr32997017 ?_
  · simp
  · decide +kernel
theorem no39835777 : ExcludesDivisor 39835777 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr39835777 ?_
  · simp
  · decide +kernel
def group13 : List ℕ := [16583993, 20106257, 28324873, 34195313, 35369401, 37717577, 41239841, 45936193, 49458457, 51806633, 58851161, 60025249, 63547513, 23422753, 32997017, 39835777]
theorem all13 : ∀ d∈group13,ExcludesDivisor d := by
  intro d h
  simp only [group13,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no16583993
  · exact h ▸ no20106257
  · exact h ▸ no28324873
  · exact h ▸ no34195313
  · exact h ▸ no35369401
  · exact h ▸ no37717577
  · exact h ▸ no41239841
  · exact h ▸ no45936193
  · exact h ▸ no49458457
  · exact h ▸ no51806633
  · exact h ▸ no58851161
  · exact h ▸ no60025249
  · exact h ▸ no63547513
  · exact h ▸ no23422753
  · exact h ▸ no32997017
  · exact h ▸ no39835777
end PowerfulEuclid.Divisors
