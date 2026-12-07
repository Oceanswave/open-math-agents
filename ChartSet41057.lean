import LinearChartForms
import Form41057x119
namespace Cofactor41057
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1223619415) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41057^2) : False := by
  apply PowerfulCofactorCharts.exclude 41057 1223619415 203 [(-12735,39032)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41057Form119.verified
end Cofactor41057
