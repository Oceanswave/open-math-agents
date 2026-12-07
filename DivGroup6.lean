import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no32179793 : ExcludesDivisor 32179793 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr32179793 ?_
  · simp
  · decide +kernel
theorem no33707617 : ExcludesDivisor 33707617 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr33707617 ?_
  · simp
  · decide +kernel
theorem no38291089 : ExcludesDivisor 38291089 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr38291089 ?_
  · simp
  · decide +kernel
theorem no39055001 : ExcludesDivisor 39055001 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr39055001 ?_
  · simp
  · decide +kernel
theorem no41346737 : ExcludesDivisor 41346737 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr41346737 ?_
  · simp
  · decide +kernel
theorem no42874561 : ExcludesDivisor 42874561 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr42874561 ?_
  · simp
  · decide +kernel
theorem no43638473 : ExcludesDivisor 43638473 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr43638473 ?_
  · simp
  · decide +kernel
theorem no49749769 : ExcludesDivisor 49749769 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr49749769 ?_
  · simp
  · decide +kernel
theorem no31343393 : ExcludesDivisor 31343393 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr31343393 ?_
  · simp
  · decide +kernel
theorem no32419561 : ExcludesDivisor 32419561 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr32419561 ?_
  · simp
  · decide +kernel
theorem no34571897 : ExcludesDivisor 34571897 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr34571897 ?_
  · simp
  · decide +kernel
theorem no37800401 : ExcludesDivisor 37800401 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr37800401 ?_
  · simp
  · decide +kernel
theorem no42105073 : ExcludesDivisor 42105073 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr42105073 ?_
  · simp
  · decide +kernel
theorem no45333577 : ExcludesDivisor 45333577 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr45333577 ?_
  · simp
  · decide +kernel
theorem no47485913 : ExcludesDivisor 47485913 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr47485913 ?_
  · simp
  · decide +kernel
theorem no53942921 : ExcludesDivisor 53942921 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr53942921 ?_
  · simp
  · decide +kernel
def group6 : List ℕ := [32179793, 33707617, 38291089, 39055001, 41346737, 42874561, 43638473, 49749769, 31343393, 32419561, 34571897, 37800401, 42105073, 45333577, 47485913, 53942921]
theorem all6 : ∀ d∈group6,ExcludesDivisor d := by
  intro d h
  simp only [group6,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no32179793
  · exact h ▸ no33707617
  · exact h ▸ no38291089
  · exact h ▸ no39055001
  · exact h ▸ no41346737
  · exact h ▸ no42874561
  · exact h ▸ no43638473
  · exact h ▸ no49749769
  · exact h ▸ no31343393
  · exact h ▸ no32419561
  · exact h ▸ no34571897
  · exact h ▸ no37800401
  · exact h ▸ no42105073
  · exact h ▸ no45333577
  · exact h ▸ no47485913
  · exact h ▸ no53942921
end PowerfulEuclid.Divisors
