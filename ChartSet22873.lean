import LinearChartForms
import Form22873x72
import Form22873x88
namespace Cofactor22873
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1807267398) (cop : x.Coprime y) (eq : x^4+y^4=b^3*22873^2) : False := by
  apply PowerfulCofactorCharts.exclude 22873 1807267398 152 [(-12505,19152),(-7385,21648)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor22873Form72.verified
  · exact Cofactor22873Form88.verified
end Cofactor22873
