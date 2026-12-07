import LinearChartForms
import Form39089x92
namespace Cofactor39089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1264352372) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39089^2) : False := by
  apply PowerfulCofactorCharts.exclude 39089 1264352372 198 [(-22161,32200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor39089Form92.verified
end Cofactor39089
