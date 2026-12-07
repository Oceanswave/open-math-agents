import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no65274337 : ExcludesDivisor 65274337 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr65274337 ?_
  · simp
  · decide +kernel
theorem no78802697 : ExcludesDivisor 78802697 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr78802697 ?_
  · simp
  · decide +kernel
theorem no81508369 : ExcludesDivisor 81508369 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr81508369 ?_
  · simp
  · decide +kernel
theorem no86919713 : ExcludesDivisor 86919713 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr86919713 ?_
  · simp
  · decide +kernel
theorem no95036729 : ExcludesDivisor 95036729 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr95036729 ?_
  · simp
  · decide +kernel
theorem no79137913 : ExcludesDivisor 79137913 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr79137913 ?_
  · simp
  · decide +kernel
theorem no95539553 : ExcludesDivisor 95539553 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr95539553 ?_
  · simp
  · decide +kernel
theorem no98819881 : ExcludesDivisor 98819881 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr98819881 ?_
  · simp
  · decide +kernel
theorem no105380537 : ExcludesDivisor 105380537 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr105380537 ?_
  · simp
  · decide +kernel
theorem no39996689 : ExcludesDivisor 39996689 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr39996689 ?_
  · simp
  · decide +kernel
theorem no48491561 : ExcludesDivisor 48491561 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr48491561 ?_
  · simp
  · decide +kernel
theorem no68312929 : ExcludesDivisor 68312929 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr68312929 ?_
  · simp
  · decide +kernel
theorem no82471049 : ExcludesDivisor 82471049 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr82471049 ?_
  · simp
  · decide +kernel
theorem no85302673 : ExcludesDivisor 85302673 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr85302673 ?_
  · simp
  · decide +kernel
theorem no90965921 : ExcludesDivisor 90965921 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr90965921 ?_
  · simp
  · decide +kernel
theorem no99460793 : ExcludesDivisor 99460793 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr99460793 ?_
  · simp
  · decide +kernel
def group19 : List ℕ := [65274337, 78802697, 81508369, 86919713, 95036729, 79137913, 95539553, 98819881, 105380537, 39996689, 48491561, 68312929, 82471049, 85302673, 90965921, 99460793]
theorem all19 : ∀ d∈group19,ExcludesDivisor d := by
  intro d h
  simp only [group19,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no65274337
  · exact h ▸ no78802697
  · exact h ▸ no81508369
  · exact h ▸ no86919713
  · exact h ▸ no95036729
  · exact h ▸ no79137913
  · exact h ▸ no95539553
  · exact h ▸ no98819881
  · exact h ▸ no105380537
  · exact h ▸ no39996689
  · exact h ▸ no48491561
  · exact h ▸ no68312929
  · exact h ▸ no82471049
  · exact h ▸ no85302673
  · exact h ▸ no90965921
  · exact h ▸ no99460793
end PowerfulEuclid.Divisors
