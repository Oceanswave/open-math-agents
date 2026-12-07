import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no59295881 : ExcludesDivisor 59295881 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr59295881 ?_
  · simp
  · decide +kernel
theorem no67358777 : ExcludesDivisor 67358777 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr67358777 ?_
  · simp
  · decide +kernel
theorem no68702593 : ExcludesDivisor 68702593 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr68702593 ?_
  · simp
  · decide +kernel
theorem no50335249 : ExcludesDivisor 50335249 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr50335249 ?_
  · simp
  · decide +kernel
theorem no56067377 : ExcludesDivisor 56067377 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr56067377 ?_
  · simp
  · decide +kernel
theorem no60366473 : ExcludesDivisor 60366473 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr60366473 ?_
  · simp
  · decide +kernel
theorem no63232537 : ExcludesDivisor 63232537 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr63232537 ?_
  · simp
  · decide +kernel
theorem no71830729 : ExcludesDivisor 71830729 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr71830729 ?_
  · simp
  · decide +kernel
theorem no61303241 : ExcludesDivisor 61303241 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr61303241 ?_
  · simp
  · decide +kernel
theorem no66003809 : ExcludesDivisor 66003809 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr66003809 ?_
  · simp
  · decide +kernel
theorem no69137521 : ExcludesDivisor 69137521 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr69137521 ?_
  · simp
  · decide +kernel
theorem no73520257 : ExcludesDivisor 73520257 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr73520257 ?_
  · simp
  · decide +kernel
theorem no77010833 : ExcludesDivisor 77010833 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr77010833 ?_
  · simp
  · decide +kernel
theorem no10713553 : ExcludesDivisor 10713553 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr10713553 ?_
  · simp
  · decide +kernel
theorem no12480737 : ExcludesDivisor 12480737 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr12480737 ?_
  · simp
  · decide +kernel
theorem no15131513 : ExcludesDivisor 15131513 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr15131513 ?_
  · simp
  · decide +kernel
def group8 : List ℕ := [59295881, 67358777, 68702593, 50335249, 56067377, 60366473, 63232537, 71830729, 61303241, 66003809, 69137521, 73520257, 77010833, 10713553, 12480737, 15131513]
theorem all8 : ∀ d∈group8,ExcludesDivisor d := by
  intro d h
  simp only [group8,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no59295881
  · exact h ▸ no67358777
  · exact h ▸ no68702593
  · exact h ▸ no50335249
  · exact h ▸ no56067377
  · exact h ▸ no60366473
  · exact h ▸ no63232537
  · exact h ▸ no71830729
  · exact h ▸ no61303241
  · exact h ▸ no66003809
  · exact h ▸ no69137521
  · exact h ▸ no73520257
  · exact h ▸ no77010833
  · exact h ▸ no10713553
  · exact h ▸ no12480737
  · exact h ▸ no15131513
end PowerfulEuclid.Divisors
