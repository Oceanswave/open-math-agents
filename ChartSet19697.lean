import LinearChartForms
import Form19697x79
namespace Cofactor19697
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1996661502) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19697^2) : False := by
  apply PowerfulCofactorCharts.exclude 19697 1996661502 141 [(-7215,18328)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19697Form79.verified
end Cofactor19697
