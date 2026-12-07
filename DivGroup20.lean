import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no56490169 : ExcludesDivisor 56490169 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr56490169 ?_
  · simp
  · decide +kernel
theorem no79581041 : ExcludesDivisor 79581041 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr79581041 ?_
  · simp
  · decide +kernel
theorem no96074521 : ExcludesDivisor 96074521 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr96074521 ?_
  · simp
  · decide +kernel
theorem no99373217 : ExcludesDivisor 99373217 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr99373217 ?_
  · simp
  · decide +kernel
theorem no105970609 : ExcludesDivisor 105970609 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr105970609 ?_
  · simp
  · decide +kernel
theorem no96483209 : ExcludesDivisor 96483209 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr96483209 ?_
  · simp
  · decide +kernel
theorem no116479729 : ExcludesDivisor 116479729 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr116479729 ?_
  · simp
  · decide +kernel
theorem no120479033 : ExcludesDivisor 120479033 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr120479033 ?_
  · simp
  · decide +kernel
theorem no61567937 : ExcludesDivisor 61567937 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr61567937 ?_
  · simp
  · decide +kernel
theorem no86734393 : ExcludesDivisor 86734393 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr86734393 ?_
  · simp
  · decide +kernel
theorem no104710433 : ExcludesDivisor 104710433 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr104710433 ?_
  · simp
  · decide +kernel
theorem no108305641 : ExcludesDivisor 108305641 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr108305641 ?_
  · simp
  · decide +kernel
theorem no105155857 : ExcludesDivisor 105155857 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr105155857 ?_
  · simp
  · decide +kernel
theorem no122501153 : ExcludesDivisor 122501153 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr122501153 ?_
  · simp
  · decide +kernel
theorem no71213617 : ExcludesDivisor 71213617 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr71213617 ?_
  · simp
  · decide +kernel
theorem no86338633 : ExcludesDivisor 86338633 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr86338633 ?_
  · simp
  · decide +kernel
def group20 : List ℕ := [56490169, 79581041, 96074521, 99373217, 105970609, 96483209, 116479729, 120479033, 61567937, 86734393, 104710433, 108305641, 105155857, 122501153, 71213617, 86338633]
theorem all20 : ∀ d∈group20,ExcludesDivisor d := by
  intro d h
  simp only [group20,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no56490169
  · exact h ▸ no79581041
  · exact h ▸ no96074521
  · exact h ▸ no99373217
  · exact h ▸ no105970609
  · exact h ▸ no96483209
  · exact h ▸ no116479729
  · exact h ▸ no120479033
  · exact h ▸ no61567937
  · exact h ▸ no86734393
  · exact h ▸ no104710433
  · exact h ▸ no108305641
  · exact h ▸ no105155857
  · exact h ▸ no122501153
  · exact h ▸ no71213617
  · exact h ▸ no86338633
end PowerfulEuclid.Divisors
