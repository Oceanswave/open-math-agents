import LinearChartForms
import Form36713x37
namespace Cofactor36713
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1318331365) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36713^2) : False := by
  apply PowerfulCofactorCharts.exclude 36713 1318331365 192 [(-33975,13912)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor36713Form37.verified
end Cofactor36713
