import LinearChartForms
import Form22457x16
import Form22457x56
namespace Cofactor22457
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1829517951) (cop : x.Coprime y) (eq : x^4+y^4=b^3*22457^2) : False := by
  apply PowerfulCofactorCharts.exclude 22457 1829517951 150 [(-21945,4768),(-16185,15568)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor22457Form16.verified
  · exact Cofactor22457Form56.verified
end Cofactor22457
