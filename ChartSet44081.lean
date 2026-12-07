import LinearChartForms
import Form44081x20
import Form44081x116
namespace Cofactor44081
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1166998261) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44081^2) : False := by
  apply PowerfulCofactorCharts.exclude 44081 1166998261 210 [(-43281,8360),(-17169,40600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor44081Form20.verified
  · exact Cofactor44081Form116.verified
end Cofactor44081
