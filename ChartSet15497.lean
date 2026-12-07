import LinearChartForms
import Form15497x11
namespace Cofactor15497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2342822641) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15497^2) : False := by
  apply PowerfulCofactorCharts.exclude 15497 2342822641 125 [(-15255,2728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15497Form11.verified
end Cofactor15497
