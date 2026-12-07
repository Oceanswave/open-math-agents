import LinearChartForms
import Form31081x84
namespace Cofactor31081
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1473130356) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31081^2) : False := by
  apply PowerfulCofactorCharts.exclude 31081 1473130356 177 [(-16969,26040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor31081Form84.verified
end Cofactor31081
