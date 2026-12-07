import LinearChartForms
import Form24601x24
import Form24601x101
namespace Cofactor24601
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1721614825) (cop : x.Coprime y) (eq : x^4+y^4=b^3*24601^2) : False := by
  apply PowerfulCofactorCharts.exclude 24601 1721614825 157 [(-23449,7440),(-4199,24240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor24601Form24.verified
  · exact Cofactor24601Form101.verified
end Cofactor24601
