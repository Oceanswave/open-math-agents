import LinearChartForms
import Form36217x109
namespace Cofactor36217
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1330340621) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36217^2) : False := by
  apply PowerfulCofactorCharts.exclude 36217 1330340621 191 [(-12455,34008)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor36217Form109.verified
end Cofactor36217
