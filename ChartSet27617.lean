import LinearChartForms
import Form27617x116
namespace Cofactor27617
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1593872219) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27617^2) : False := by
  apply PowerfulCofactorCharts.exclude 27617 1593872219 167 [(-705,27608)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor27617Form116.verified
end Cofactor27617
