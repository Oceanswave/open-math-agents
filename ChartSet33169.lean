import LinearChartForms
import Form33169x87
import Form33169x120
namespace Cofactor33169
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1410640176) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33169^2) : False := by
  apply PowerfulCofactorCharts.exclude 33169 1410640176 183 [(-18031,27840),(-4369,32880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor33169Form87.verified
  · exact Cofactor33169Form120.verified
end Cofactor33169
