import LinearChartForms
import Form27961x85
namespace Cofactor27961
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1580772485) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27961^2) : False := by
  apply PowerfulCofactorCharts.exclude 27961 1580772485 168 [(-13511,24480)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor27961Form85.verified
end Cofactor27961
