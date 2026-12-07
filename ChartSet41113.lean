import LinearChartForms
import Form41113x48
namespace Cofactor41113
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1222508035) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41113^2) : False := by
  apply PowerfulCofactorCharts.exclude 41113 1222508035 203 [(-36505,18912)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41113Form48.verified
end Cofactor41113
