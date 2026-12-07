import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no21316657 : ExcludesDivisor 21316657 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr21316657 ?_
  · simp
  · decide +kernel
theorem no25734617 : ExcludesDivisor 25734617 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr25734617 ?_
  · simp
  · decide +kernel
theorem no26618209 : ExcludesDivisor 26618209 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr26618209 ?_
  · simp
  · decide +kernel
theorem no28385393 : ExcludesDivisor 28385393 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr28385393 ?_
  · simp
  · decide +kernel
theorem no31036169 : ExcludesDivisor 31036169 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr31036169 ?_
  · simp
  · decide +kernel
theorem no34570537 : ExcludesDivisor 34570537 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr34570537 ?_
  · simp
  · decide +kernel
theorem no37221313 : ExcludesDivisor 37221313 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr37221313 ?_
  · simp
  · decide +kernel
theorem no38988497 : ExcludesDivisor 38988497 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr38988497 ?_
  · simp
  · decide +kernel
theorem no44290049 : ExcludesDivisor 44290049 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr44290049 ?_
  · simp
  · decide +kernel
theorem no45173641 : ExcludesDivisor 45173641 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr45173641 ?_
  · simp
  · decide +kernel
theorem no47824417 : ExcludesDivisor 47824417 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr47824417 ?_
  · simp
  · decide +kernel
theorem no49591601 : ExcludesDivisor 49591601 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr49591601 ?_
  · simp
  · decide +kernel
theorem no50475193 : ExcludesDivisor 50475193 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr50475193 ?_
  · simp
  · decide +kernel
theorem no13602601 : ExcludesDivisor 13602601 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr13602601 ?_
  · simp
  · decide +kernel
theorem no16491649 : ExcludesDivisor 16491649 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr16491649 ?_
  · simp
  · decide +kernel
theorem no23232761 : ExcludesDivisor 23232761 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr23232761 ?_
  · simp
  · decide +kernel
def group9 : List ℕ := [21316657, 25734617, 26618209, 28385393, 31036169, 34570537, 37221313, 38988497, 44290049, 45173641, 47824417, 49591601, 50475193, 13602601, 16491649, 23232761]
theorem all9 : ∀ d∈group9,ExcludesDivisor d := by
  intro d h
  simp only [group9,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no21316657
  · exact h ▸ no25734617
  · exact h ▸ no26618209
  · exact h ▸ no28385393
  · exact h ▸ no31036169
  · exact h ▸ no34570537
  · exact h ▸ no37221313
  · exact h ▸ no38988497
  · exact h ▸ no44290049
  · exact h ▸ no45173641
  · exact h ▸ no47824417
  · exact h ▸ no49591601
  · exact h ▸ no50475193
  · exact h ▸ no13602601
  · exact h ▸ no16491649
  · exact h ▸ no23232761
end PowerfulEuclid.Divisors
