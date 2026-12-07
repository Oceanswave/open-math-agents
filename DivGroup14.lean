import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no41203529 : ExcludesDivisor 41203529 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr41203529 ?_
  · simp
  · decide +kernel
theorem no43939033 : ExcludesDivisor 43939033 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr43939033 ?_
  · simp
  · decide +kernel
theorem no48042289 : ExcludesDivisor 48042289 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr48042289 ?_
  · simp
  · decide +kernel
theorem no53513297 : ExcludesDivisor 53513297 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr53513297 ?_
  · simp
  · decide +kernel
theorem no57616553 : ExcludesDivisor 57616553 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr57616553 ?_
  · simp
  · decide +kernel
theorem no60352057 : ExcludesDivisor 60352057 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr60352057 ?_
  · simp
  · decide +kernel
theorem no68558569 : ExcludesDivisor 68558569 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr68558569 ?_
  · simp
  · decide +kernel
theorem no69926321 : ExcludesDivisor 69926321 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr69926321 ?_
  · simp
  · decide +kernel
theorem no40005233 : ExcludesDivisor 40005233 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr40005233 ?_
  · simp
  · decide +kernel
theorem no48296473 : ExcludesDivisor 48296473 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr48296473 ?_
  · simp
  · decide +kernel
theorem no49954721 : ExcludesDivisor 49954721 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr49954721 ?_
  · simp
  · decide +kernel
theorem no53271217 : ExcludesDivisor 53271217 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr53271217 ?_
  · simp
  · decide +kernel
theorem no58245961 : ExcludesDivisor 58245961 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr58245961 ?_
  · simp
  · decide +kernel
theorem no64878953 : ExcludesDivisor 64878953 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr64878953 ?_
  · simp
  · decide +kernel
theorem no69853697 : ExcludesDivisor 69853697 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr69853697 ?_
  · simp
  · decide +kernel
theorem no73170193 : ExcludesDivisor 73170193 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr73170193 ?_
  · simp
  · decide +kernel
def group14 : List ℕ := [41203529, 43939033, 48042289, 53513297, 57616553, 60352057, 68558569, 69926321, 40005233, 48296473, 49954721, 53271217, 58245961, 64878953, 69853697, 73170193]
theorem all14 : ∀ d∈group14,ExcludesDivisor d := by
  intro d h
  simp only [group14,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no41203529
  · exact h ▸ no43939033
  · exact h ▸ no48042289
  · exact h ▸ no53513297
  · exact h ▸ no57616553
  · exact h ▸ no60352057
  · exact h ▸ no68558569
  · exact h ▸ no69926321
  · exact h ▸ no40005233
  · exact h ▸ no48296473
  · exact h ▸ no49954721
  · exact h ▸ no53271217
  · exact h ▸ no58245961
  · exact h ▸ no64878953
  · exact h ▸ no69853697
  · exact h ▸ no73170193
end PowerfulEuclid.Divisors
