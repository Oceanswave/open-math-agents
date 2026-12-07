import LinearChartForms
import Form23017x56
namespace Cofactor23017
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1799721711) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23017^2) : False := by
  apply PowerfulCofactorCharts.exclude 23017 1799721711 152 [(-16745,15792)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23017Form56.verified
end Cofactor23017
