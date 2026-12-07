import LinearChartForms
import Form28169x40
import Form28169x112
namespace Cofactor28169
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1572981257) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28169^2) : False := by
  apply PowerfulCofactorCharts.exclude 28169 1572981257 168 [(-24969,13040),(-3081,28000)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor28169Form40.verified
  · exact Cofactor28169Form112.verified
end Cofactor28169
