import LinearChartForms
import Form41897x59
namespace Cofactor41897
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1207209237) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41897^2) : False := by
  apply PowerfulCofactorCharts.exclude 41897 1207209237 205 [(-34935,23128)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41897Form59.verified
end Cofactor41897
