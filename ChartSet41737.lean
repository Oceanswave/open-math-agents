import LinearChartForms
import Form41737x11
namespace Cofactor41737
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1210292517) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41737^2) : False := by
  apply PowerfulCofactorCharts.exclude 41737 1210292517 205 [(-41495,4488)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41737Form11.verified
end Cofactor41737
