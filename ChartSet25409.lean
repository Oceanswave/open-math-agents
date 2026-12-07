import LinearChartForms
import Form25409x95
namespace Cofactor25409
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1684920647) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25409^2) : False := by
  apply PowerfulCofactorCharts.exclude 25409 1684920647 160 [(-7359,24320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25409Form95.verified
end Cofactor25409
