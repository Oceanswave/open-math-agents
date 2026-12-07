import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no28047841 : ExcludesDivisor 28047841 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr28047841 ?_
  · simp
  · decide +kernel
theorem no29010857 : ExcludesDivisor 29010857 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr29010857 ?_
  · simp
  · decide +kernel
theorem no30936889 : ExcludesDivisor 30936889 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr30936889 ?_
  · simp
  · decide +kernel
theorem no33825937 : ExcludesDivisor 33825937 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr33825937 ?_
  · simp
  · decide +kernel
theorem no37678001 : ExcludesDivisor 37678001 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr37678001 ?_
  · simp
  · decide +kernel
theorem no40567049 : ExcludesDivisor 40567049 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr40567049 ?_
  · simp
  · decide +kernel
theorem no42493081 : ExcludesDivisor 42493081 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr42493081 ?_
  · simp
  · decide +kernel
theorem no48271177 : ExcludesDivisor 48271177 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr48271177 ?_
  · simp
  · decide +kernel
theorem no49234193 : ExcludesDivisor 49234193 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr49234193 ?_
  · simp
  · decide +kernel
theorem no52123241 : ExcludesDivisor 52123241 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr52123241 ?_
  · simp
  · decide +kernel
theorem no54049273 : ExcludesDivisor 54049273 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr54049273 ?_
  · simp
  · decide +kernel
theorem no55012289 : ExcludesDivisor 55012289 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr55012289 ?_
  · simp
  · decide +kernel
theorem no19211921 : ExcludesDivisor 19211921 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr19211921 ?_
  · simp
  · decide +kernel
theorem no27064969 : ExcludesDivisor 27064969 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr27064969 ?_
  · simp
  · decide +kernel
theorem no32674289 : ExcludesDivisor 32674289 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr32674289 ?_
  · simp
  · decide +kernel
theorem no33796153 : ExcludesDivisor 33796153 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr33796153 ?_
  · simp
  · decide +kernel
def group10 : List ℕ := [28047841, 29010857, 30936889, 33825937, 37678001, 40567049, 42493081, 48271177, 49234193, 52123241, 54049273, 55012289, 19211921, 27064969, 32674289, 33796153]
theorem all10 : ∀ d∈group10,ExcludesDivisor d := by
  intro d h
  simp only [group10,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no28047841
  · exact h ▸ no29010857
  · exact h ▸ no30936889
  · exact h ▸ no33825937
  · exact h ▸ no37678001
  · exact h ▸ no40567049
  · exact h ▸ no42493081
  · exact h ▸ no48271177
  · exact h ▸ no49234193
  · exact h ▸ no52123241
  · exact h ▸ no54049273
  · exact h ▸ no55012289
  · exact h ▸ no19211921
  · exact h ▸ no27064969
  · exact h ▸ no32674289
  · exact h ▸ no33796153
end PowerfulEuclid.Divisors
