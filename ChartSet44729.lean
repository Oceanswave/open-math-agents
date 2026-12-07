import LinearChartForms
import Form44729x52
namespace Cofactor44729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1155699810) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44729^2) : False := by
  apply PowerfulCofactorCharts.exclude 44729 1155699810 212 [(-39321,21320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor44729Form52.verified
end Cofactor44729
