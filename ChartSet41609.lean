import LinearChartForms
import Form41609x20
namespace Cofactor41609
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1212773360) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41609^2) : False := by
  apply PowerfulCofactorCharts.exclude 41609 1212773360 204 [(-40809,8120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41609Form20.verified
end Cofactor41609
