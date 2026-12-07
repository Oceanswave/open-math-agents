import DivisorRoots
import PrimeWitness
namespace PowerfulEuclid.Divisors
open PowerfulCRT
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
theorem no41748209 : ExcludesDivisor 41748209 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr41748209 ?_
  · simp
  · decide +kernel
theorem no7639817 : ExcludesDivisor 7639817 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr7639817 ?_
  · simp
  · decide +kernel
theorem no9262433 : ExcludesDivisor 9262433 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr9262433 ?_
  · simp
  · decide +kernel
theorem no13048537 : ExcludesDivisor 13048537 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr13048537 ?_
  · simp
  · decide +kernel
theorem no15752897 : ExcludesDivisor 15752897 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr15752897 ?_
  · simp
  · decide +kernel
theorem no16293769 : ExcludesDivisor 16293769 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr16293769 ?_
  · simp
  · decide +kernel
theorem no17375513 : ExcludesDivisor 17375513 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr17375513 ?_
  · simp
  · decide +kernel
theorem no18998129 : ExcludesDivisor 18998129 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr18998129 ?_
  · simp
  · decide +kernel
theorem no21161617 : ExcludesDivisor 21161617 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr21161617 ?_
  · simp
  · decide +kernel
theorem no22784233 : ExcludesDivisor 22784233 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr22784233 ?_
  · simp
  · decide +kernel
theorem no23865977 : ExcludesDivisor 23865977 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr23865977 ?_
  · simp
  · decide +kernel
theorem no27111209 : ExcludesDivisor 27111209 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr27111209 ?_
  · simp
  · decide +kernel
theorem no27652081 : ExcludesDivisor 27652081 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr27652081 ?_
  · simp
  · decide +kernel
theorem no29274697 : ExcludesDivisor 29274697 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr29274697 ?_
  · simp
  · decide +kernel
theorem no30356441 : ExcludesDivisor 30356441 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr30356441 ?_
  · simp
  · decide +kernel
theorem no30897313 : ExcludesDivisor 30897313 := by
  refine exclude_divisor (bad:=[]) (by decide) (by decide) ?_ rr30897313 ?_
  · simp
  · decide +kernel
def group3 : List ℕ := [41748209, 7639817, 9262433, 13048537, 15752897, 16293769, 17375513, 18998129, 21161617, 22784233, 23865977, 27111209, 27652081, 29274697, 30356441, 30897313]
theorem all3 : ∀ d∈group3,ExcludesDivisor d := by
  intro d h
  simp only [group3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact h ▸ no41748209
  · exact h ▸ no7639817
  · exact h ▸ no9262433
  · exact h ▸ no13048537
  · exact h ▸ no15752897
  · exact h ▸ no16293769
  · exact h ▸ no17375513
  · exact h ▸ no18998129
  · exact h ▸ no21161617
  · exact h ▸ no22784233
  · exact h ▸ no23865977
  · exact h ▸ no27111209
  · exact h ▸ no27652081
  · exact h ▸ no29274697
  · exact h ▸ no30356441
  · exact h ▸ no30897313
end PowerfulEuclid.Divisors
