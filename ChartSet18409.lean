import LinearChartForms
import Form18409x45
import Form18409x72
namespace Cofactor18409
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2088739930) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18409^2) : False := by
  apply PowerfulCofactorCharts.exclude 18409 2088739930 136 [(-14359,11520),(-8041,16560)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor18409Form45.verified
  · exact Cofactor18409Form72.verified
end Cofactor18409
