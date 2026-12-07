import LinearChartForms
import Form21569x95
namespace Cofactor21569
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1879393962) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21569^2) : False := by
  apply PowerfulCofactorCharts.exclude 21569 1879393962 147 [(-3519,21280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21569Form95.verified
end Cofactor21569
