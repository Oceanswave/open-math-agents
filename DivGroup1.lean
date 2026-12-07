import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no23252617 : ExcludesDivisor 23252617 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr23252617 ?_
  · simp
  · decide +kernel
theorem no26509001 : ExcludesDivisor 26509001 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr26509001 ?_
  · simp
  · decide +kernel
theorem no28951289 : ExcludesDivisor 28951289 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr28951289 ?_
  · simp
  · decide +kernel
theorem no29358337 : ExcludesDivisor 29358337 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr29358337 ?_
  · simp
  · decide +kernel
theorem no30172433 : ExcludesDivisor 30172433 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr30172433 ?_
  · simp
  · decide +kernel
theorem no30579481 : ExcludesDivisor 30579481 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr30579481 ?_
  · simp
  · decide +kernel
theorem no31393577 : ExcludesDivisor 31393577 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr31393577 ?_
  · simp
  · decide +kernel
theorem no32614721 : ExcludesDivisor 32614721 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr32614721 ?_
  · simp
  · decide +kernel
theorem no34242913 : ExcludesDivisor 34242913 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr34242913 ?_
  · simp
  · decide +kernel
theorem no6017201 : ExcludesDivisor 6017201 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr6017201 ?_
  · simp
  · decide +kernel
theorem no7009729 : ExcludesDivisor 7009729 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr7009729 ?_
  · simp
  · decide +kernel
theorem no8498521 : ExcludesDivisor 8498521 := by
  refine exclude_divisor (bad:=[2]) (by decide) (by decide) ?_ rr8498521 ?_
  · intro p h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst p
    norm_num
  · decide +kernel
theorem no11972369 : ExcludesDivisor 11972369 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr11972369 ?_
  · simp
  · decide +kernel
theorem no14453689 : ExcludesDivisor 14453689 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr14453689 ?_
  · simp
  · decide +kernel
theorem no14949953 : ExcludesDivisor 14949953 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr14949953 ?_
  · simp
  · decide +kernel
theorem no15942481 : ExcludesDivisor 15942481 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr15942481 ?_
  · simp
  · decide +kernel
def group1 : List ℕ := [23252617, 26509001, 28951289, 29358337, 30172433, 30579481, 31393577, 32614721, 34242913, 6017201, 7009729, 8498521, 11972369, 14453689, 14949953, 15942481]
theorem all1 : ∀ d∈group1,ExcludesDivisor d := by
  intro d h
  simp only [group1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no23252617
  · exact h ▸ no26509001
  · exact h ▸ no28951289
  · exact h ▸ no29358337
  · exact h ▸ no30172433
  · exact h ▸ no30579481
  · exact h ▸ no31393577
  · exact h ▸ no32614721
  · exact h ▸ no34242913
  · exact h ▸ no6017201
  · exact h ▸ no7009729
  · exact h ▸ no8498521
  · exact h ▸ no11972369
  · exact h ▸ no14453689
  · exact h ▸ no14949953
  · exact h ▸ no15942481
end PowerfulEuclid.Divisors
