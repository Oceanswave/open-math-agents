import LinearChartForms
import Form30809x35
namespace Cofactor30809
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1481788089) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30809^2) : False := by
  apply PowerfulCofactorCharts.exclude 30809 1481788089 176 [(-28359,12040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor30809Form35.verified
end Cofactor30809
