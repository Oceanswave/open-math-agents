import LinearChartForms
import Form22049x32
import Form22049x40
namespace Cofactor22049
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1852018139) (cop : x.Coprime y) (eq : x^4+y^4=b^3*22049^2) : False := by
  apply PowerfulCofactorCharts.exclude 22049 1852018139 149 [(-20001,9280),(-18849,11440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor22049Form32.verified
  · exact Cofactor22049Form40.verified
end Cofactor22049
