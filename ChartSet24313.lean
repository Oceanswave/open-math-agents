import LinearChartForms
import Form24313x52
import Form24313x83
namespace Cofactor24313
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1735183733) (cop : x.Coprime y) (eq : x^4+y^4=b^3*24313^2) : False := by
  apply PowerfulCofactorCharts.exclude 24313 1735183733 156 [(-18905,15288),(-10535,21912)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor24313Form52.verified
  · exact Cofactor24313Form83.verified
end Cofactor24313
