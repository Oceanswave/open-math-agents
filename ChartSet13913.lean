import LinearChartForms
import Form13913x37
namespace Cofactor13913
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2517429464) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13913^2) : False := by
  apply PowerfulCofactorCharts.exclude 13913 2517429464 118 [(-11175,8288)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13913Form37.verified
end Cofactor13913
