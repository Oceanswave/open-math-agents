import LinearChartForms
import Form43889x25
namespace Cofactor43889
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1170399274) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43889^2) : False := by
  apply PowerfulCofactorCharts.exclude 43889 1170399274 210 [(-42639,10400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor43889Form25.verified
end Cofactor43889
