import LinearChartForms
import Form23761x55
namespace Cofactor23761
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1761954509) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23761^2) : False := by
  apply PowerfulCofactorCharts.exclude 23761 1761954509 155 [(-17711,15840)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23761Form55.verified
end Cofactor23761
