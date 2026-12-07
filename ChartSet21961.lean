import LinearChartForms
import Form21961x35
namespace Cofactor21961
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1856962327) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21961^2) : False := by
  apply PowerfulCofactorCharts.exclude 21961 1856962327 149 [(-19511,10080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21961Form35.verified
end Cofactor21961
