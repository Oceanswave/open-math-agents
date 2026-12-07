import LinearChartForms
import Form28729x75
namespace Cofactor28729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1552473377) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28729^2) : False := by
  apply PowerfulCofactorCharts.exclude 28729 1552473377 170 [(-17479,22800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor28729Form75.verified
end Cofactor28729
