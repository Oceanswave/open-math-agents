import LinearChartForms
import Form27281x41
namespace Cofactor27281
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1606932535) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27281^2) : False := by
  apply PowerfulCofactorCharts.exclude 27281 1606932535 166 [(-23919,13120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor27281Form41.verified
end Cofactor27281
