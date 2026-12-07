import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no36039881 : ExcludesDivisor 36039881 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr36039881 ?_
  · simp
  · decide +kernel
theorem no39405473 : ExcludesDivisor 39405473 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr39405473 ?_
  · simp
  · decide +kernel
theorem no43892929 : ExcludesDivisor 43892929 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr43892929 ?_
  · simp
  · decide +kernel
theorem no47258521 : ExcludesDivisor 47258521 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr47258521 ?_
  · simp
  · decide +kernel
theorem no49502249 : ExcludesDivisor 49502249 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr49502249 ?_
  · simp
  · decide +kernel
theorem no56233433 : ExcludesDivisor 56233433 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr56233433 ?_
  · simp
  · decide +kernel
theorem no57355297 : ExcludesDivisor 57355297 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr57355297 ?_
  · simp
  · decide +kernel
theorem no60720889 : ExcludesDivisor 60720889 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr60720889 ?_
  · simp
  · decide +kernel
theorem no62964617 : ExcludesDivisor 62964617 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr62964617 ?_
  · simp
  · decide +kernel
theorem no32813281 : ExcludesDivisor 32813281 := by
  refine exclude_divisor (bad:=[2]) (by decide) (by decide) ?_ rr32813281 ?_
  · intro p h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst p
    norm_num
  · decide +kernel
theorem no39613961 : ExcludesDivisor 39613961 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr39613961 ?_
  · simp
  · decide +kernel
theorem no40974097 : ExcludesDivisor 40974097 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr40974097 ?_
  · simp
  · decide +kernel
theorem no43694369 : ExcludesDivisor 43694369 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr43694369 ?_
  · simp
  · decide +kernel
theorem no47774777 : ExcludesDivisor 47774777 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr47774777 ?_
  · simp
  · decide +kernel
theorem no53215321 : ExcludesDivisor 53215321 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr53215321 ?_
  · simp
  · decide +kernel
theorem no57295729 : ExcludesDivisor 57295729 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr57295729 ?_
  · simp
  · decide +kernel
def group11 : List ℕ := [36039881, 39405473, 43892929, 47258521, 49502249, 56233433, 57355297, 60720889, 62964617, 32813281, 39613961, 40974097, 43694369, 47774777, 53215321, 57295729]
theorem all11 : ∀ d∈group11,ExcludesDivisor d := by
  intro d h
  simp only [group11,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no36039881
  · exact h ▸ no39405473
  · exact h ▸ no43892929
  · exact h ▸ no47258521
  · exact h ▸ no49502249
  · exact h ▸ no56233433
  · exact h ▸ no57355297
  · exact h ▸ no60720889
  · exact h ▸ no62964617
  · exact h ▸ no32813281
  · exact h ▸ no39613961
  · exact h ▸ no40974097
  · exact h ▸ no43694369
  · exact h ▸ no47774777
  · exact h ▸ no53215321
  · exact h ▸ no57295729
end PowerfulEuclid.Divisors
