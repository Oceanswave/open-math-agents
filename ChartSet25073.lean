import LinearChartForms
import Form25073x68
namespace Cofactor25073
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1699940160) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25073^2) : False := by
  apply PowerfulCofactorCharts.exclude 25073 1699940160 159 [(-15825,19448)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25073Form68.verified
end Cofactor25073
