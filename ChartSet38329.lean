import LinearChartForms
import Form38329x77
namespace Cofactor38329
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1281010949) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38329^2) : False := by
  apply PowerfulCofactorCharts.exclude 38329 1281010949 196 [(-26471,27720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor38329Form77.verified
end Cofactor38329
