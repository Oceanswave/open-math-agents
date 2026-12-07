import LinearChartForms
import Form31849x68
namespace Cofactor31849
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1449352310) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31849^2) : False := by
  apply PowerfulCofactorCharts.exclude 31849 1449352310 179 [(-22601,22440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor31849Form68.verified
end Cofactor31849
