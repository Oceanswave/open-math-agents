import LinearChartForms
import Form25097x76
namespace Cofactor25097
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1698856230) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25097^2) : False := by
  apply PowerfulCofactorCharts.exclude 25097 1698856230 159 [(-13545,21128)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25097Form76.verified
end Cofactor25097
