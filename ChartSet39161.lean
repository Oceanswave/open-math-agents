import LinearChartForms
import Form39161x80
namespace Cofactor39161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1262802168) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39161^2) : False := by
  apply PowerfulCofactorCharts.exclude 39161 1262802168 198 [(-26361,28960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor39161Form80.verified
end Cofactor39161
