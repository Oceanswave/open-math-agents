import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no98743769 : ExcludesDivisor 98743769 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr98743769 ?_
  · simp
  · decide +kernel
theorem no102134113 : ExcludesDivisor 102134113 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr102134113 ?_
  · simp
  · decide +kernel
theorem no50793161 : ExcludesDivisor 50793161 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr50793161 ?_
  · simp
  · decide +kernel
theorem no61320241 : ExcludesDivisor 61320241 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr61320241 ?_
  · simp
  · decide +kernel
theorem no63425657 : ExcludesDivisor 63425657 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr63425657 ?_
  · simp
  · decide +kernel
theorem no67636489 : ExcludesDivisor 67636489 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr67636489 ?_
  · simp
  · decide +kernel
theorem no73952737 : ExcludesDivisor 73952737 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr73952737 ?_
  · simp
  · decide +kernel
theorem no82374401 : ExcludesDivisor 82374401 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr82374401 ?_
  · simp
  · decide +kernel
theorem no86385449 : ExcludesDivisor 86385449 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr86385449 ?_
  · simp
  · decide +kernel
theorem no89351473 : ExcludesDivisor 89351473 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr89351473 ?_
  · simp
  · decide +kernel
theorem no95283521 : ExcludesDivisor 95283521 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr95283521 ?_
  · simp
  · decide +kernel
theorem no107869913 : ExcludesDivisor 107869913 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr107869913 ?_
  · simp
  · decide +kernel
theorem no104732801 : ExcludesDivisor 104732801 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr104732801 ?_
  · simp
  · decide +kernel
theorem no108328777 : ExcludesDivisor 108328777 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr108328777 ?_
  · simp
  · decide +kernel
theorem no25838569 : ExcludesDivisor 25838569 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr25838569 ?_
  · simp
  · decide +kernel
theorem no30100601 : ExcludesDivisor 30100601 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr30100601 ?_
  · simp
  · decide +kernel
def group17 : List ℕ := [98743769, 102134113, 50793161, 61320241, 63425657, 67636489, 73952737, 82374401, 86385449, 89351473, 95283521, 107869913, 104732801, 108328777, 25838569, 30100601]
theorem all17 : ∀ d∈group17,ExcludesDivisor d := by
  intro d h
  simp only [group17,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no98743769
  · exact h ▸ no102134113
  · exact h ▸ no50793161
  · exact h ▸ no61320241
  · exact h ▸ no63425657
  · exact h ▸ no67636489
  · exact h ▸ no73952737
  · exact h ▸ no82374401
  · exact h ▸ no86385449
  · exact h ▸ no89351473
  · exact h ▸ no95283521
  · exact h ▸ no107869913
  · exact h ▸ no104732801
  · exact h ▸ no108328777
  · exact h ▸ no25838569
  · exact h ▸ no30100601
end PowerfulEuclid.Divisors
