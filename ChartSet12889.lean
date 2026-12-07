import Form12889x35
namespace Cofactor12889
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2649059331) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12889^2) : False := by
  apply PowerfulCofactorCharts.exclude 12889 2649059331 114 [(-10439,7560)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor12889Form35.verified
end Cofactor12889
