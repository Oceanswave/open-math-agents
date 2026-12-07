import LinearChartForms
import Form31249x55
namespace Cofactor31249
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1467845745) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31249^2) : False := by
  apply PowerfulCofactorCharts.exclude 31249 1467845745 177 [(-25199,18480)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor31249Form55.verified
end Cofactor31249
