import LinearChartForms
import Form38377x136
namespace Cofactor38377
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1279942577) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38377^2) : False := by
  apply PowerfulCofactorCharts.exclude 38377 1279942577 196 [(-1385,38352)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor38377Form136.verified
end Cofactor38377
