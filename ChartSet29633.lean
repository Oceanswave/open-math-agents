import LinearChartForms
import Form29633x7
namespace Cofactor29633
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1520736910) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29633^2) : False := by
  apply PowerfulCofactorCharts.exclude 29633 1520736910 173 [(-29535,2408)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor29633Form7.verified
end Cofactor29633
