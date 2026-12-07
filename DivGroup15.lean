import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no68038097 : ExcludesDivisor 68038097 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr68038097 ?_
  · simp
  · decide +kernel
theorem no70374169 : ExcludesDivisor 70374169 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr70374169 ?_
  · simp
  · decide +kernel
theorem no75046313 : ExcludesDivisor 75046313 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr75046313 ?_
  · simp
  · decide +kernel
theorem no82054529 : ExcludesDivisor 82054529 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr82054529 ?_
  · simp
  · decide +kernel
theorem no91398817 : ExcludesDivisor 91398817 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr91398817 ?_
  · simp
  · decide +kernel
theorem no84959489 : ExcludesDivisor 84959489 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr84959489 ?_
  · simp
  · decide +kernel
theorem no90599953 : ExcludesDivisor 90599953 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr90599953 ?_
  · simp
  · decide +kernel
theorem no99060649 : ExcludesDivisor 99060649 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr99060649 ?_
  · simp
  · decide +kernel
theorem no93710681 : ExcludesDivisor 93710681 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr93710681 ?_
  · simp
  · decide +kernel
theorem no102461873 : ExcludesDivisor 102461873 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr102461873 ?_
  · simp
  · decide +kernel
theorem no25528169 : ExcludesDivisor 25528169 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr25528169 ?_
  · simp
  · decide +kernel
theorem no35963041 : ExcludesDivisor 35963041 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr35963041 ?_
  · simp
  · decide +kernel
theorem no43416521 : ExcludesDivisor 43416521 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr43416521 ?_
  · simp
  · decide +kernel
theorem no44907217 : ExcludesDivisor 44907217 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr44907217 ?_
  · simp
  · decide +kernel
theorem no47888609 : ExcludesDivisor 47888609 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr47888609 ?_
  · simp
  · decide +kernel
theorem no52360697 : ExcludesDivisor 52360697 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr52360697 ?_
  · simp
  · decide +kernel
def group15 : List ℕ := [68038097, 70374169, 75046313, 82054529, 91398817, 84959489, 90599953, 99060649, 93710681, 102461873, 25528169, 35963041, 43416521, 44907217, 47888609, 52360697]
theorem all15 : ∀ d∈group15,ExcludesDivisor d := by
  intro d h
  simp only [group15,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no68038097
  · exact h ▸ no70374169
  · exact h ▸ no75046313
  · exact h ▸ no82054529
  · exact h ▸ no91398817
  · exact h ▸ no84959489
  · exact h ▸ no90599953
  · exact h ▸ no99060649
  · exact h ▸ no93710681
  · exact h ▸ no102461873
  · exact h ▸ no25528169
  · exact h ▸ no35963041
  · exact h ▸ no43416521
  · exact h ▸ no44907217
  · exact h ▸ no47888609
  · exact h ▸ no52360697
end PowerfulEuclid.Divisors
