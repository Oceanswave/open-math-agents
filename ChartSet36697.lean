import LinearChartForms
import Form36697x99
namespace Cofactor36697
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1318714535) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36697^2) : False := by
  apply PowerfulCofactorCharts.exclude 36697 1318714535 192 [(-17095,32472)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor36697Form99.verified
end Cofactor36697
