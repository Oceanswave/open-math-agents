import LinearChartForms
import Form27793x108
namespace Cofactor27793
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1587136268) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27793^2) : False := by
  apply PowerfulCofactorCharts.exclude 27793 1587136268 167 [(-4465,27432)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor27793Form108.verified
end Cofactor27793
