import LinearChartForms
import Form41593x108
namespace Cofactor41593
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1213084360) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41593^2) : False := by
  apply PowerfulCofactorCharts.exclude 41593 1213084360 204 [(-18265,37368)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41593Form108.verified
end Cofactor41593
