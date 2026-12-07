import LinearChartForms
import Form31729x20
namespace Cofactor31729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1453004339) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31729^2) : False := by
  apply PowerfulCofactorCharts.exclude 31729 1453004339 179 [(-30929,7080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor31729Form20.verified
end Cofactor31729
