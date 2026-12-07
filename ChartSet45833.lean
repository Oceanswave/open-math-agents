import LinearChartForms
import Form45833x68
namespace Cofactor45833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1137065923) (cop : x.Coprime y) (eq : x^4+y^4=b^3*45833^2) : False := by
  apply PowerfulCofactorCharts.exclude 45833 1137065923 215 [(-36585,27608)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor45833Form68.verified
end Cofactor45833
