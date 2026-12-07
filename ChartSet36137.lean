import LinearChartForms
import Form36137x64
namespace Cofactor36137
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1332303301) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36137^2) : False := by
  apply PowerfulCofactorCharts.exclude 36137 1332303301 191 [(-27945,22912)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor36137Form64.verified
end Cofactor36137
