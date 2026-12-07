import LinearChartForms
import Form41161x56
namespace Cofactor41161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1221557429) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41161^2) : False := by
  apply PowerfulCofactorCharts.exclude 41161 1221557429 203 [(-34889,21840)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41161Form56.verified
end Cofactor41161
