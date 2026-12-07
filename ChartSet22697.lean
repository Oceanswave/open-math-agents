import LinearChartForms
import Form22697x104
namespace Cofactor22697
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1816598129) (cop : x.Coprime y) (eq : x^4+y^4=b^3*22697^2) : False := by
  apply PowerfulCofactorCharts.exclude 22697 1816598129 151 [(-1065,22672)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor22697Form104.verified
end Cofactor22697
