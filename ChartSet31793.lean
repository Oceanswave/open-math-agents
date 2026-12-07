import LinearChartForms
import Form31793x47
namespace Cofactor31793
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1451053731) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31793^2) : False := by
  apply PowerfulCofactorCharts.exclude 31793 1451053731 179 [(-27375,16168)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor31793Form47.verified
end Cofactor31793
