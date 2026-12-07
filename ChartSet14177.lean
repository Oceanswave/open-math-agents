import LinearChartForms
import Form14177x4
namespace Cofactor14177
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2486079094) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14177^2) : False := by
  apply PowerfulCofactorCharts.exclude 14177 2486079094 120 [(-14145,952)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor14177Form4.verified
end Cofactor14177
