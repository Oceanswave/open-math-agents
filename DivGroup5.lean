import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no31583161 : ExcludesDivisor 31583161 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr31583161 ?_
  · simp
  · decide +kernel
theorem no32213249 : ExcludesDivisor 32213249 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr32213249 ?_
  · simp
  · decide +kernel
theorem no34103513 : ExcludesDivisor 34103513 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr34103513 ?_
  · simp
  · decide +kernel
theorem no35363689 : ExcludesDivisor 35363689 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr35363689 ?_
  · simp
  · decide +kernel
theorem no35993777 : ExcludesDivisor 35993777 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr35993777 ?_
  · simp
  · decide +kernel
theorem no41034481 : ExcludesDivisor 41034481 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr41034481 ?_
  · simp
  · decide +kernel
theorem no44815009 : ExcludesDivisor 44815009 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr44815009 ?_
  · simp
  · decide +kernel
theorem no45445097 : ExcludesDivisor 45445097 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr45445097 ?_
  · simp
  · decide +kernel
theorem no46705273 : ExcludesDivisor 46705273 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr46705273 ?_
  · simp
  · decide +kernel
theorem no47335361 : ExcludesDivisor 47335361 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr47335361 ?_
  · simp
  · decide +kernel
theorem no18429377 : ExcludesDivisor 18429377 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr18429377 ?_
  · simp
  · decide +kernel
theorem no22248937 : ExcludesDivisor 22248937 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr22248937 ?_
  · simp
  · decide +kernel
theorem no23012849 : ExcludesDivisor 23012849 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr23012849 ?_
  · simp
  · decide +kernel
theorem no24540673 : ExcludesDivisor 24540673 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr24540673 ?_
  · simp
  · decide +kernel
theorem no26832409 : ExcludesDivisor 26832409 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr26832409 ?_
  · simp
  · decide +kernel
theorem no29888057 : ExcludesDivisor 29888057 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr29888057 ?_
  · simp
  · decide +kernel
def group5 : List ℕ := [31583161, 32213249, 34103513, 35363689, 35993777, 41034481, 44815009, 45445097, 46705273, 47335361, 18429377, 22248937, 23012849, 24540673, 26832409, 29888057]
theorem all5 : ∀ d∈group5,ExcludesDivisor d := by
  intro d h
  simp only [group5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no31583161
  · exact h ▸ no32213249
  · exact h ▸ no34103513
  · exact h ▸ no35363689
  · exact h ▸ no35993777
  · exact h ▸ no41034481
  · exact h ▸ no44815009
  · exact h ▸ no45445097
  · exact h ▸ no46705273
  · exact h ▸ no47335361
  · exact h ▸ no18429377
  · exact h ▸ no22248937
  · exact h ▸ no23012849
  · exact h ▸ no24540673
  · exact h ▸ no26832409
  · exact h ▸ no29888057
end PowerfulEuclid.Divisors
