import LinearChartForms
import Form41017x51
namespace Cofactor41017
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1224414806) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41017^2) : False := by
  apply PowerfulCofactorCharts.exclude 41017 1224414806 203 [(-35815,19992)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41017Form51.verified
end Cofactor41017
