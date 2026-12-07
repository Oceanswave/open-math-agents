import LinearChartForms
import Form27481x16
namespace Cofactor27481
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1599126473) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27481^2) : False := by
  apply PowerfulCofactorCharts.exclude 27481 1599126473 166 [(-26969,5280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor27481Form16.verified
end Cofactor27481
