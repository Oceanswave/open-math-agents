import LinearChartForms
import Form25793x97
namespace Cofactor25793
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1668155745) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25793^2) : False := by
  apply PowerfulCofactorCharts.exclude 25793 1668155745 161 [(-6975,24832)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25793Form97.verified
end Cofactor25793
