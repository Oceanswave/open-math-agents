import LinearChartForms
import Form27329x65
namespace Cofactor27329
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1605050399) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27329^2) : False := by
  apply PowerfulCofactorCharts.exclude 27329 1605050399 166 [(-18879,19760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor27329Form65.verified
end Cofactor27329
