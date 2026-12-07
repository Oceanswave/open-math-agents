import LinearChartForms
import Form25801x60
namespace Cofactor25801
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1667810902) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25801^2) : False := by
  apply PowerfulCofactorCharts.exclude 25801 1667810902 161 [(-18601,17880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25801Form60.verified
end Cofactor25801
