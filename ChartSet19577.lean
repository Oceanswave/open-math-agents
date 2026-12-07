import LinearChartForms
import Form19577x16
namespace Cofactor19577
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2004812403) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19577^2) : False := by
  apply PowerfulCofactorCharts.exclude 19577 2004812403 140 [(-19065,4448)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19577Form16.verified
end Cofactor19577
