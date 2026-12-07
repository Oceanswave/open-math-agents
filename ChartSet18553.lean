import LinearChartForms
import Form18553x83
namespace Cofactor18553
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2077917997) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18553^2) : False := by
  apply PowerfulCofactorCharts.exclude 18553 2077917997 137 [(-4775,17928)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18553Form83.verified
end Cofactor18553
