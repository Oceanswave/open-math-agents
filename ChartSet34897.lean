import LinearChartForms
import Form34897x119
namespace Cofactor34897
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1363679898) (cop : x.Coprime y) (eq : x^4+y^4=b^3*34897^2) : False := by
  apply PowerfulCofactorCharts.exclude 34897 1363679898 187 [(-6575,34272)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor34897Form119.verified
end Cofactor34897
