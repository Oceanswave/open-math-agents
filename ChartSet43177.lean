import LinearChartForms
import Form43177x69
namespace Cofactor43177
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1183230961) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43177^2) : False := by
  apply PowerfulCofactorCharts.exclude 43177 1183230961 208 [(-33655,27048)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor43177Form69.verified
end Cofactor43177
