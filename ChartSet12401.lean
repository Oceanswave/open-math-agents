import Form12401x49
namespace Cofactor12401
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2718107920) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12401^2) : False := by
  apply PowerfulCofactorCharts.exclude 12401 2718107920 112 [(-7599,9800)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor12401Form49.verified
end Cofactor12401
