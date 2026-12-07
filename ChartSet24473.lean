import LinearChartForms
import Form24473x37
namespace Cofactor24473
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1727612592) (cop : x.Coprime y) (eq : x^4+y^4=b^3*24473^2) : False := by
  apply PowerfulCofactorCharts.exclude 24473 1727612592 157 [(-21735,11248)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor24473Form37.verified
end Cofactor24473
