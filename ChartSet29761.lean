import LinearChartForms
import Form29761x95
namespace Cofactor29761
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1516373389) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29761^2) : False := by
  apply PowerfulCofactorCharts.exclude 29761 1516373389 173 [(-11711,27360)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor29761Form95.verified
end Cofactor29761
