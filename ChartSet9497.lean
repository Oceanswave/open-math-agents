import Form9497x61
namespace Cofactor9497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3247233677) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9497^2) : False := by
  apply PowerfulCofactorCharts.exclude 9497 3247233677 98 [(-2055,9272)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor9497Form61.verified
end Cofactor9497
