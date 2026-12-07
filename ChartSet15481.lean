import LinearChartForms
import Form15481x45
import Form15481x60
namespace Cofactor15481
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2344436606) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15481^2) : False := by
  apply PowerfulCofactorCharts.exclude 15481 2344436606 125 [(-11431,10440),(-8281,13080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor15481Form45.verified
  · exact Cofactor15481Form60.verified
end Cofactor15481
