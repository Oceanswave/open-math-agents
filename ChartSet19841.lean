import LinearChartForms
import Form19841x95
namespace Cofactor19841
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1986989000) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19841^2) : False := by
  apply PowerfulCofactorCharts.exclude 19841 1986989000 141 [(-1791,19760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19841Form95.verified
end Cofactor19841
