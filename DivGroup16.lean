import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no58323481 : ExcludesDivisor 58323481 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr58323481 ?_
  · simp
  · decide +kernel
theorem no62795569 : ExcludesDivisor 62795569 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr62795569 ?_
  · simp
  · decide +kernel
theorem no65776961 : ExcludesDivisor 65776961 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr65776961 ?_
  · simp
  · decide +kernel
theorem no43601209 : ExcludesDivisor 43601209 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr43601209 ?_
  · simp
  · decide +kernel
theorem no52637729 : ExcludesDivisor 52637729 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr52637729 ?_
  · simp
  · decide +kernel
theorem no54445033 : ExcludesDivisor 54445033 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr54445033 ?_
  · simp
  · decide +kernel
theorem no58059641 : ExcludesDivisor 58059641 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr58059641 ?_
  · simp
  · decide +kernel
theorem no63481553 : ExcludesDivisor 63481553 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr63481553 ?_
  · simp
  · decide +kernel
theorem no70710769 : ExcludesDivisor 70710769 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr70710769 ?_
  · simp
  · decide +kernel
theorem no76132681 : ExcludesDivisor 76132681 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr76132681 ?_
  · simp
  · decide +kernel
theorem no79747289 : ExcludesDivisor 79747289 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr79747289 ?_
  · simp
  · decide +kernel
theorem no74153881 : ExcludesDivisor 74153881 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr74153881 ?_
  · simp
  · decide +kernel
theorem no76699937 : ExcludesDivisor 76699937 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr76699937 ?_
  · simp
  · decide +kernel
theorem no81792049 : ExcludesDivisor 81792049 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr81792049 ?_
  · simp
  · decide +kernel
theorem no89430217 : ExcludesDivisor 89430217 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr89430217 ?_
  · simp
  · decide +kernel
theorem no92596297 : ExcludesDivisor 92596297 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr92596297 ?_
  · simp
  · decide +kernel
def group16 : List ℕ := [58323481, 62795569, 65776961, 43601209, 52637729, 54445033, 58059641, 63481553, 70710769, 76132681, 79747289, 74153881, 76699937, 81792049, 89430217, 92596297]
theorem all16 : ∀ d∈group16,ExcludesDivisor d := by
  intro d h
  simp only [group16,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no58323481
  · exact h ▸ no62795569
  · exact h ▸ no65776961
  · exact h ▸ no43601209
  · exact h ▸ no52637729
  · exact h ▸ no54445033
  · exact h ▸ no58059641
  · exact h ▸ no63481553
  · exact h ▸ no70710769
  · exact h ▸ no76132681
  · exact h ▸ no79747289
  · exact h ▸ no74153881
  · exact h ▸ no76699937
  · exact h ▸ no81792049
  · exact h ▸ no89430217
  · exact h ▸ no92596297
end PowerfulEuclid.Divisors
