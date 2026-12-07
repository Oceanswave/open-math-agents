import LinearChartForms
import Form39241x100
namespace Cofactor39241
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1261085281) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39241^2) : False := by
  apply PowerfulCofactorCharts.exclude 39241 1261085281 199 [(-19241,34200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor39241Form100.verified
end Cofactor39241
