import LinearChartForms
import Form46601x125
namespace Cofactor46601
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1124538538) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46601^2) : False := by
  apply PowerfulCofactorCharts.exclude 46601 1124538538 216 [(-15351,44000)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor46601Form125.verified
end Cofactor46601
