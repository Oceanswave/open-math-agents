import LinearChartForms
import Form31121x65
namespace Cofactor31121
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1471867803) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31121^2) : False := by
  apply PowerfulCofactorCharts.exclude 31121 1471867803 177 [(-22671,21320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor31121Form65.verified
end Cofactor31121
