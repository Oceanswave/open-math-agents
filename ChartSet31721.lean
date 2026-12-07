import LinearChartForms
import Form31721x115
namespace Cofactor31721
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1453248626) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31721^2) : False := by
  apply PowerfulCofactorCharts.exclude 31721 1453248626 179 [(-5271,31280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor31721Form115.verified
end Cofactor31721
