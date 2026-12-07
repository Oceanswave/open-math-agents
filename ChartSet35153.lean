import LinearChartForms
import Form35153x128
namespace Cofactor35153
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1357051215) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35153^2) : False := by
  apply PowerfulCofactorCharts.exclude 35153 1357051215 188 [(-2385,35072)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor35153Form128.verified
end Cofactor35153
