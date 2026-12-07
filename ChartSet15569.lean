import LinearChartForms
import Form15569x55
namespace Cofactor15569
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2335594023) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15569^2) : False := by
  apply PowerfulCofactorCharts.exclude 15569 2335594023 125 [(-9519,12320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15569Form55.verified
end Cofactor15569
