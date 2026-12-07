import LinearChartForms
import Form18353x88
namespace Cofactor18353
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2092986649) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18353^2) : False := by
  apply PowerfulCofactorCharts.exclude 18353 2092986649 136 [(-2865,18128)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18353Form88.verified
end Cofactor18353
