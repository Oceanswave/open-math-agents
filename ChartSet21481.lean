import LinearChartForms
import Form21481x40
namespace Cofactor21481
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1884523269) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21481^2) : False := by
  apply PowerfulCofactorCharts.exclude 21481 1884523269 147 [(-18281,11280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21481Form40.verified
end Cofactor21481
