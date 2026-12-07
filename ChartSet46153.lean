import LinearChartForms
import Form46153x28
namespace Cofactor46153
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1131803963) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46153^2) : False := by
  apply PowerfulCofactorCharts.exclude 46153 1131803963 215 [(-44585,11928)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor46153Form28.verified
end Cofactor46153
