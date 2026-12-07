import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no55019089 : ExcludesDivisor 55019089 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr55019089 ?_
  · simp
  · decide +kernel
theorem no58247593 : ExcludesDivisor 58247593 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr58247593 ?_
  · simp
  · decide +kernel
theorem no60399929 : ExcludesDivisor 60399929 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr60399929 ?_
  · simp
  · decide +kernel
theorem no61476097 : ExcludesDivisor 61476097 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr61476097 ?_
  · simp
  · decide +kernel
theorem no39138641 : ExcludesDivisor 39138641 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr39138641 ?_
  · simp
  · decide +kernel
theorem no41737057 : ExcludesDivisor 41737057 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr41737057 ?_
  · simp
  · decide +kernel
theorem no45634681 : ExcludesDivisor 45634681 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr45634681 ?_
  · simp
  · decide +kernel
theorem no50831513 : ExcludesDivisor 50831513 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr50831513 ?_
  · simp
  · decide +kernel
theorem no54729137 : ExcludesDivisor 54729137 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr54729137 ?_
  · simp
  · decide +kernel
theorem no57327553 : ExcludesDivisor 57327553 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr57327553 ?_
  · simp
  · decide +kernel
theorem no65122801 : ExcludesDivisor 65122801 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr65122801 ?_
  · simp
  · decide +kernel
theorem no66422009 : ExcludesDivisor 66422009 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr66422009 ?_
  · simp
  · decide +kernel
theorem no43170089 : ExcludesDivisor 43170089 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr43170089 ?_
  · simp
  · decide +kernel
theorem no47201537 : ExcludesDivisor 47201537 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr47201537 ?_
  · simp
  · decide +kernel
theorem no52576801 : ExcludesDivisor 52576801 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr52576801 ?_
  · simp
  · decide +kernel
theorem no56608249 : ExcludesDivisor 56608249 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr56608249 ?_
  · simp
  · decide +kernel
def group7 : List ℕ := [55019089, 58247593, 60399929, 61476097, 39138641, 41737057, 45634681, 50831513, 54729137, 57327553, 65122801, 66422009, 43170089, 47201537, 52576801, 56608249]
theorem all7 : ∀ d∈group7,ExcludesDivisor d := by
  intro d h
  simp only [group7,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no55019089
  · exact h ▸ no58247593
  · exact h ▸ no60399929
  · exact h ▸ no61476097
  · exact h ▸ no39138641
  · exact h ▸ no41737057
  · exact h ▸ no45634681
  · exact h ▸ no50831513
  · exact h ▸ no54729137
  · exact h ▸ no57327553
  · exact h ▸ no65122801
  · exact h ▸ no66422009
  · exact h ▸ no43170089
  · exact h ▸ no47201537
  · exact h ▸ no52576801
  · exact h ▸ no56608249
end PowerfulEuclid.Divisors
