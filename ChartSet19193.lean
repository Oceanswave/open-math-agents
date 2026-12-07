import LinearChartForms
import Form19193x53
import Form19193x88
namespace Cofactor19193
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2031464600) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19193^2) : False := by
  apply PowerfulCofactorCharts.exclude 19193 2031464600 139 [(-13575,13568),(-3705,18832)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor19193Form53.verified
  · exact Cofactor19193Form88.verified
end Cofactor19193
