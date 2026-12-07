import LinearChartForms
import Form29537x119
namespace Cofactor29537
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1524030221) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29537^2) : False := by
  apply PowerfulCofactorCharts.exclude 29537 1524030221 172 [(-1215,29512)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor29537Form119.verified
end Cofactor29537
