import LinearChartForms
import Form40289x17
namespace Cofactor40289
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1239120406) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40289^2) : False := by
  apply PowerfulCofactorCharts.exclude 40289 1239120406 201 [(-39711,6800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor40289Form17.verified
end Cofactor40289
