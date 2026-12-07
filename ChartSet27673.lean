import LinearChartForms
import Form27673x112
namespace Cofactor27673
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1591721218) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27673^2) : False := by
  apply PowerfulCofactorCharts.exclude 27673 1591721218 167 [(-2585,27552)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor27673Form112.verified
end Cofactor27673
