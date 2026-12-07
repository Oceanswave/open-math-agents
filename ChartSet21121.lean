import LinearChartForms
import Form21121x39
namespace Cofactor21121
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1905876916) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21121^2) : False := by
  apply PowerfulCofactorCharts.exclude 21121 1905876916 146 [(-18079,10920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21121Form39.verified
end Cofactor21121
