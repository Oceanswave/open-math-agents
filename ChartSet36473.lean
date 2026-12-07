import LinearChartForms
import Form36473x83
namespace Cofactor36473
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1324108306) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36473^2) : False := by
  apply PowerfulCofactorCharts.exclude 36473 1324108306 191 [(-22695,28552)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor36473Form83.verified
end Cofactor36473
