import LinearChartForms
import Form37201x120
namespace Cofactor37201
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1306776828) (cop : x.Coprime y) (eq : x^4+y^4=b^3*37201^2) : False := by
  apply PowerfulCofactorCharts.exclude 37201 1306776828 193 [(-8401,36240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor37201Form120.verified
end Cofactor37201
