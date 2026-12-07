import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no121630337 : ExcludesDivisor 121630337 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr121630337 ?_
  · simp
  · decide +kernel
theorem no100580057 : ExcludesDivisor 100580057 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr100580057 ?_
  · simp
  · decide +kernel
theorem no141693073 : ExcludesDivisor 141693073 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr141693073 ?_
  · simp
  · decide +kernel
theorem no109620961 : ExcludesDivisor 109620961 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr109620961 ?_
  · simp
  · decide +kernel
theorem no133647473 : ExcludesDivisor 133647473 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr133647473 ?_
  · simp
  · decide +kernel
def group21 : List ℕ := [121630337, 100580057, 141693073, 109620961, 133647473]
theorem all21 : ∀ d∈group21,ExcludesDivisor d := by
  intro d h
  simp only [group21,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h
  · exact h ▸ no121630337
  · exact h ▸ no100580057
  · exact h ▸ no141693073
  · exact h ▸ no109620961
  · exact h ▸ no133647473
end PowerfulEuclid.Divisors
