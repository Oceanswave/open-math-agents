import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no17431273 : ExcludesDivisor 17431273 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr17431273 ?_
  · simp
  · decide +kernel
theorem no19416329 : ExcludesDivisor 19416329 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr19416329 ?_
  · simp
  · decide +kernel
theorem no20905121 : ExcludesDivisor 20905121 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr20905121 ?_
  · simp
  · decide +kernel
theorem no21897649 : ExcludesDivisor 21897649 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr21897649 ?_
  · simp
  · decide +kernel
theorem no24875233 : ExcludesDivisor 24875233 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr24875233 ?_
  · simp
  · decide +kernel
theorem no25371497 : ExcludesDivisor 25371497 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr25371497 ?_
  · simp
  · decide +kernel
theorem no26860289 : ExcludesDivisor 26860289 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr26860289 ?_
  · simp
  · decide +kernel
theorem no27852817 : ExcludesDivisor 27852817 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr27852817 ?_
  · simp
  · decide +kernel
theorem no28349081 : ExcludesDivisor 28349081 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr28349081 ?_
  · simp
  · decide +kernel
theorem no32319193 : ExcludesDivisor 32319193 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr32319193 ?_
  · simp
  · decide +kernel
theorem no35296777 : ExcludesDivisor 35296777 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr35296777 ?_
  · simp
  · decide +kernel
theorem no35793041 : ExcludesDivisor 35793041 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr35793041 ?_
  · simp
  · decide +kernel
theorem no36785569 : ExcludesDivisor 36785569 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr36785569 ?_
  · simp
  · decide +kernel
theorem no37281833 : ExcludesDivisor 37281833 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr37281833 ?_
  · simp
  · decide +kernel
theorem no38274361 : ExcludesDivisor 38274361 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr38274361 ?_
  · simp
  · decide +kernel
theorem no39763153 : ExcludesDivisor 39763153 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr39763153 ?_
  · simp
  · decide +kernel
def group2 : List ℕ := [17431273, 19416329, 20905121, 21897649, 24875233, 25371497, 26860289, 27852817, 28349081, 32319193, 35296777, 35793041, 36785569, 37281833, 38274361, 39763153]
theorem all2 : ∀ d∈group2,ExcludesDivisor d := by
  intro d h
  simp only [group2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no17431273
  · exact h ▸ no19416329
  · exact h ▸ no20905121
  · exact h ▸ no21897649
  · exact h ▸ no24875233
  · exact h ▸ no25371497
  · exact h ▸ no26860289
  · exact h ▸ no27852817
  · exact h ▸ no28349081
  · exact h ▸ no32319193
  · exact h ▸ no35296777
  · exact h ▸ no35793041
  · exact h ▸ no36785569
  · exact h ▸ no37281833
  · exact h ▸ no38274361
  · exact h ▸ no39763153
end PowerfulEuclid.Divisors
