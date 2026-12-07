import LinearChartForms
import Form25561x35
namespace Cofactor25561
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1678234356) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25561^2) : False := by
  apply PowerfulCofactorCharts.exclude 25561 1678234356 160 [(-23111,10920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25561Form35.verified
end Cofactor25561
