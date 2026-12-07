import LinearChartForms
import Form21673x8
namespace Cofactor21673
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1873376841) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21673^2) : False := by
  apply PowerfulCofactorCharts.exclude 21673 1873376841 148 [(-21545,2352)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21673Form8.verified
end Cofactor21673
