import LinearChartForms
import Form23081x59
namespace Cofactor23081
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1796393274) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23081^2) : False := by
  apply PowerfulCofactorCharts.exclude 23081 1796393274 152 [(-16119,16520)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23081Form59.verified
end Cofactor23081
