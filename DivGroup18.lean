import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no36493649 : ExcludesDivisor 36493649 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr36493649 ?_
  · simp
  · decide +kernel
theorem no51410761 : ExcludesDivisor 51410761 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr51410761 ?_
  · simp
  · decide +kernel
theorem no62065841 : ExcludesDivisor 62065841 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr62065841 ?_
  · simp
  · decide +kernel
theorem no64196857 : ExcludesDivisor 64196857 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr64196857 ?_
  · simp
  · decide +kernel
theorem no68458889 : ExcludesDivisor 68458889 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr68458889 ?_
  · simp
  · decide +kernel
theorem no74851937 : ExcludesDivisor 74851937 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr74851937 ?_
  · simp
  · decide +kernel
theorem no83376001 : ExcludesDivisor 83376001 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr83376001 ?_
  · simp
  · decide +kernel
theorem no32806273 : ExcludesDivisor 32806273 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr32806273 ?_
  · simp
  · decide +kernel
theorem no39773977 : ExcludesDivisor 39773977 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr39773977 ?_
  · simp
  · decide +kernel
theorem no56031953 : ExcludesDivisor 56031953 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr56031953 ?_
  · simp
  · decide +kernel
theorem no67644793 : ExcludesDivisor 67644793 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr67644793 ?_
  · simp
  · decide +kernel
theorem no69967361 : ExcludesDivisor 69967361 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr69967361 ?_
  · simp
  · decide +kernel
theorem no74612497 : ExcludesDivisor 74612497 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr74612497 ?_
  · simp
  · decide +kernel
theorem no81580201 : ExcludesDivisor 81580201 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr81580201 ?_
  · simp
  · decide +kernel
theorem no90870473 : ExcludesDivisor 90870473 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr90870473 ?_
  · simp
  · decide +kernel
theorem no46334633 : ExcludesDivisor 46334633 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr46334633 ?_
  · simp
  · decide +kernel
def group18 : List ℕ := [36493649, 51410761, 62065841, 64196857, 68458889, 74851937, 83376001, 32806273, 39773977, 56031953, 67644793, 69967361, 74612497, 81580201, 90870473, 46334633]
theorem all18 : ∀ d∈group18,ExcludesDivisor d := by
  intro d h
  simp only [group18,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no36493649
  · exact h ▸ no51410761
  · exact h ▸ no62065841
  · exact h ▸ no64196857
  · exact h ▸ no68458889
  · exact h ▸ no74851937
  · exact h ▸ no83376001
  · exact h ▸ no32806273
  · exact h ▸ no39773977
  · exact h ▸ no56031953
  · exact h ▸ no67644793
  · exact h ▸ no69967361
  · exact h ▸ no74612497
  · exact h ▸ no81580201
  · exact h ▸ no90870473
  · exact h ▸ no46334633
end PowerfulEuclid.Divisors
