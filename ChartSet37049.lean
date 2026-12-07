import LinearChartForms
import Form37049x107
namespace Cofactor37049
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1310348575) (cop : x.Coprime y) (eq : x^4+y^4=b^3*37049^2) : False := by
  apply PowerfulCofactorCharts.exclude 37049 1310348575 193 [(-14151,34240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor37049Form107.verified
end Cofactor37049
