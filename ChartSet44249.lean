import LinearChartForms
import Form44249x140
namespace Cofactor44249
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1164042563) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44249^2) : False := by
  apply PowerfulCofactorCharts.exclude 44249 1164042563 211 [(-5049,43960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor44249Form140.verified
end Cofactor44249
