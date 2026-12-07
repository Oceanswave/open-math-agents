import LinearChartForms
import Form36793x117
namespace Cofactor36793
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1316419683) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36793^2) : False := by
  apply PowerfulCofactorCharts.exclude 36793 1316419683 192 [(-9415,35568)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor36793Form117.verified
end Cofactor36793
