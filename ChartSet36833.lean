import LinearChartForms
import Form36833x128
namespace Cofactor36833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1315466438) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36833^2) : False := by
  apply PowerfulCofactorCharts.exclude 36833 1315466438 192 [(-4065,36608)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor36833Form128.verified
end Cofactor36833
