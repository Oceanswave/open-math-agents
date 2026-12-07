import LinearChartForms
import Form41281x84
namespace Cofactor41281
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1219188979) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41281^2) : False := by
  apply PowerfulCofactorCharts.exclude 41281 1219188979 204 [(-27169,31080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41281Form84.verified
end Cofactor41281
