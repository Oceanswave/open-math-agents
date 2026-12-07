import LinearChartForms
import Form38561x100
namespace Cofactor38561
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1275867698) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38561^2) : False := by
  apply PowerfulCofactorCharts.exclude 38561 1275867698 197 [(-18561,33800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor38561Form100.verified
end Cofactor38561
