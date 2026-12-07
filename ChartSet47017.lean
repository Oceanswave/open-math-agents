import LinearChartForms
import Form47017x19
namespace Cofactor47017
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1117895542) (cop : x.Coprime y) (eq : x^4+y^4=b^3*47017^2) : False := by
  apply PowerfulCofactorCharts.exclude 47017 1117895542 217 [(-46295,8208)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor47017Form19.verified
end Cofactor47017
