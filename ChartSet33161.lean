import LinearChartForms
import Form33161x20
namespace Cofactor33161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1410867042) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33161^2) : False := by
  apply PowerfulCofactorCharts.exclude 33161 1410867042 183 [(-32361,7240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor33161Form20.verified
end Cofactor33161
