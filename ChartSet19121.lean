import LinearChartForms
import Form19121x25
namespace Cofactor19121
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2036561049) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19121^2) : False := by
  apply PowerfulCofactorCharts.exclude 19121 2036561049 139 [(-17871,6800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19121Form25.verified
end Cofactor19121
