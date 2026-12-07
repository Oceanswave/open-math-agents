import LinearChartForms
import Form29833x72
namespace Cofactor29833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1513932628) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29833^2) : False := by
  apply PowerfulCofactorCharts.exclude 29833 1513932628 173 [(-19465,22608)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor29833Form72.verified
end Cofactor29833
