import LinearChartForms
import Form22129x15
namespace Cofactor22129
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1847551877) (cop : x.Coprime y) (eq : x^4+y^4=b^3*22129^2) : False := by
  apply PowerfulCofactorCharts.exclude 22129 1847551877 149 [(-21679,4440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor22129Form15.verified
end Cofactor22129
