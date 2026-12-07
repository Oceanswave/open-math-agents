import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no35224289 : ExcludesDivisor 35224289 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr35224289 ?_
  · simp
  · decide +kernel
theorem no38469521 : ExcludesDivisor 38469521 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr38469521 ?_
  · simp
  · decide +kernel
theorem no39010393 : ExcludesDivisor 39010393 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr39010393 ?_
  · simp
  · decide +kernel
theorem no40092137 : ExcludesDivisor 40092137 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr40092137 ?_
  · simp
  · decide +kernel
theorem no40633009 : ExcludesDivisor 40633009 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr40633009 ?_
  · simp
  · decide +kernel
theorem no41714753 : ExcludesDivisor 41714753 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr41714753 ?_
  · simp
  · decide +kernel
theorem no43337369 : ExcludesDivisor 43337369 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr43337369 ?_
  · simp
  · decide +kernel
theorem no10790257 : ExcludesDivisor 10790257 := by
  refine exclude_divisor (bad:=[622129]) (by decide) (by decide) ?_ rr10790257 ?_
  · intro p h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst p
    norm_num
  · decide +kernel
theorem no15200873 : ExcludesDivisor 15200873 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr15200873 ?_
  · simp
  · decide +kernel
theorem no18351313 : ExcludesDivisor 18351313 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr18351313 ?_
  · simp
  · decide +kernel
theorem no18981401 : ExcludesDivisor 18981401 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr18981401 ?_
  · simp
  · decide +kernel
theorem no20241577 : ExcludesDivisor 20241577 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr20241577 ?_
  · simp
  · decide +kernel
theorem no22131841 : ExcludesDivisor 22131841 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr22131841 ?_
  · simp
  · decide +kernel
theorem no24652193 : ExcludesDivisor 24652193 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr24652193 ?_
  · simp
  · decide +kernel
theorem no26542457 : ExcludesDivisor 26542457 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr26542457 ?_
  · simp
  · decide +kernel
theorem no27802633 : ExcludesDivisor 27802633 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr27802633 ?_
  · simp
  · decide +kernel
def group4 : List ℕ := [35224289, 38469521, 39010393, 40092137, 40633009, 41714753, 43337369, 10790257, 15200873, 18351313, 18981401, 20241577, 22131841, 24652193, 26542457, 27802633]
theorem all4 : ∀ d∈group4,ExcludesDivisor d := by
  intro d h
  simp only [group4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no35224289
  · exact h ▸ no38469521
  · exact h ▸ no39010393
  · exact h ▸ no40092137
  · exact h ▸ no40633009
  · exact h ▸ no41714753
  · exact h ▸ no43337369
  · exact h ▸ no10790257
  · exact h ▸ no15200873
  · exact h ▸ no18351313
  · exact h ▸ no18981401
  · exact h ▸ no20241577
  · exact h ▸ no22131841
  · exact h ▸ no24652193
  · exact h ▸ no26542457
  · exact h ▸ no27802633
end PowerfulEuclid.Divisors
