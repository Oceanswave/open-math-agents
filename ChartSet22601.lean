import LinearChartForms
import Form22601x20
import Form22601x85
namespace Cofactor22601
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1821738615) (cop : x.Coprime y) (eq : x^4+y^4=b^3*22601^2) : False := by
  apply PowerfulCofactorCharts.exclude 22601 1821738615 151 [(-21801,5960),(-8151,21080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor22601Form20.verified
  · exact Cofactor22601Form85.verified
end Cofactor22601
