import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no4528409 : ExcludesDivisor 4528409 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr4528409 ?_
  · simp
  · decide +kernel
theorem no4935457 : ExcludesDivisor 4935457 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr4935457 ?_
  · simp
  · decide +kernel
theorem no5749553 : ExcludesDivisor 5749553 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr5749553 ?_
  · simp
  · decide +kernel
theorem no6970697 : ExcludesDivisor 6970697 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr6970697 ?_
  · simp
  · decide +kernel
theorem no9820033 : ExcludesDivisor 9820033 := by
  refine exclude_divisor (bad:=[521]) (by decide) (by decide) ?_ rr9820033 ?_
  · intro p h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst p
    norm_num
  · decide +kernel
theorem no11855273 : ExcludesDivisor 11855273 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr11855273 ?_
  · simp
  · decide +kernel
theorem no12262321 : ExcludesDivisor 12262321 := by
  refine exclude_divisor (bad:=[1129]) (by decide) (by decide) ?_ rr12262321 ?_
  · intro p h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst p
    norm_num
  · decide +kernel
theorem no13076417 : ExcludesDivisor 13076417 := by
  refine exclude_divisor (bad:=[508513, 362403613095889]) (by decide) (by decide) ?_ rr13076417 ?_
  · intro p h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h <;> subst p <;> first | exact largeWitness | norm_num
  · decide +kernel
theorem no14297561 : ExcludesDivisor 14297561 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr14297561 ?_
  · simp
  · decide +kernel
theorem no15925753 : ExcludesDivisor 15925753 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr15925753 ?_
  · simp
  · decide +kernel
theorem no17146897 : ExcludesDivisor 17146897 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr17146897 ?_
  · simp
  · decide +kernel
theorem no17960993 : ExcludesDivisor 17960993 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr17960993 ?_
  · simp
  · decide +kernel
theorem no20403281 : ExcludesDivisor 20403281 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr20403281 ?_
  · simp
  · decide +kernel
theorem no20810329 : ExcludesDivisor 20810329 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr20810329 ?_
  · simp
  · decide +kernel
theorem no22031473 : ExcludesDivisor 22031473 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr22031473 ?_
  · simp
  · decide +kernel
theorem no22845569 : ExcludesDivisor 22845569 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr22845569 ?_
  · simp
  · decide +kernel
def group0 : List ℕ := [4528409, 4935457, 5749553, 6970697, 9820033, 11855273, 12262321, 13076417, 14297561, 15925753, 17146897, 17960993, 20403281, 20810329, 22031473, 22845569]
theorem all0 : ∀ d∈group0,ExcludesDivisor d := by
  intro d h
  simp only [group0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no4528409
  · exact h ▸ no4935457
  · exact h ▸ no5749553
  · exact h ▸ no6970697
  · exact h ▸ no9820033
  · exact h ▸ no11855273
  · exact h ▸ no12262321
  · exact h ▸ no13076417
  · exact h ▸ no14297561
  · exact h ▸ no15925753
  · exact h ▸ no17146897
  · exact h ▸ no17960993
  · exact h ▸ no20403281
  · exact h ▸ no20810329
  · exact h ▸ no22031473
  · exact h ▸ no22845569
end PowerfulEuclid.Divisors
