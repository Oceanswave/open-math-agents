import LinearChartForms
import Form19609x3
namespace Cofactor19609
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2002630702) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19609^2) : False := by
  apply PowerfulCofactorCharts.exclude 19609 2002630702 141 [(-19591,840)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19609Form3.verified
end Cofactor19609
