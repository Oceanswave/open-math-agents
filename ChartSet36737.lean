import LinearChartForms
import Form36737x16
import Form36737x104
namespace Cofactor36737
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1317757132) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36737^2) : False := by
  apply PowerfulCofactorCharts.exclude 36737 1317757132 192 [(-36225,6112),(-15105,33488)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor36737Form16.verified
  · exact Cofactor36737Form104.verified
end Cofactor36737
