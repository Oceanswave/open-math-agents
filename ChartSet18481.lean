import LinearChartForms
import Form18481x16
namespace Cofactor18481
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2083311397) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18481^2) : False := by
  apply PowerfulCofactorCharts.exclude 18481 2083311397 136 [(-17969,4320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18481Form16.verified
end Cofactor18481
