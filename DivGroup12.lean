import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no60016001 : ExcludesDivisor 60016001 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr60016001 ?_
  · simp
  · decide +kernel
theorem no68176817 : ExcludesDivisor 68176817 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr68176817 ?_
  · simp
  · decide +kernel
theorem no69536953 : ExcludesDivisor 69536953 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr69536953 ?_
  · simp
  · decide +kernel
theorem no55806529 : ExcludesDivisor 55806529 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr55806529 ?_
  · simp
  · decide +kernel
theorem no57722633 : ExcludesDivisor 57722633 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr57722633 ?_
  · simp
  · decide +kernel
theorem no61554841 : ExcludesDivisor 61554841 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr61554841 ?_
  · simp
  · decide +kernel
theorem no67303153 : ExcludesDivisor 67303153 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr67303153 ?_
  · simp
  · decide +kernel
theorem no74967569 : ExcludesDivisor 74967569 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr74967569 ?_
  · simp
  · decide +kernel
theorem no80715881 : ExcludesDivisor 80715881 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr80715881 ?_
  · simp
  · decide +kernel
theorem no69685873 : ExcludesDivisor 69685873 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr69685873 ?_
  · simp
  · decide +kernel
theorem no74312321 : ExcludesDivisor 74312321 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr74312321 ?_
  · simp
  · decide +kernel
theorem no81251993 : ExcludesDivisor 81251993 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr81251993 ?_
  · simp
  · decide +kernel
theorem no90504889 : ExcludesDivisor 90504889 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr90504889 ?_
  · simp
  · decide +kernel
theorem no76863817 : ExcludesDivisor 76863817 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr76863817 ?_
  · simp
  · decide +kernel
theorem no84041761 : ExcludesDivisor 84041761 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr84041761 ?_
  · simp
  · decide +kernel
theorem no89621297 : ExcludesDivisor 89621297 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr89621297 ?_
  · simp
  · decide +kernel
def group12 : List ℕ := [60016001, 68176817, 69536953, 55806529, 57722633, 61554841, 67303153, 74967569, 80715881, 69685873, 74312321, 81251993, 90504889, 76863817, 84041761, 89621297]
theorem all12 : ∀ d∈group12,ExcludesDivisor d := by
  intro d h
  simp only [group12,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no60016001
  · exact h ▸ no68176817
  · exact h ▸ no69536953
  · exact h ▸ no55806529
  · exact h ▸ no57722633
  · exact h ▸ no61554841
  · exact h ▸ no67303153
  · exact h ▸ no74967569
  · exact h ▸ no80715881
  · exact h ▸ no69685873
  · exact h ▸ no74312321
  · exact h ▸ no81251993
  · exact h ▸ no90504889
  · exact h ▸ no76863817
  · exact h ▸ no84041761
  · exact h ▸ no89621297
end PowerfulEuclid.Divisors
