import LinearChartForms
import Form38177x124
namespace Cofactor38177
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1284408888) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38177^2) : False := by
  apply PowerfulCofactorCharts.exclude 38177 1284408888 196 [(-7425,37448)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor38177Form124.verified
end Cofactor38177
