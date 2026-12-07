import LinearChartForms
import Form46369x12
import Form46369x105
namespace Cofactor46369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1128286385) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46369^2) : False := by
  apply PowerfulCofactorCharts.exclude 46369 1128286385 216 [(-46081,5160),(-24319,39480)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor46369Form12.verified
  · exact Cofactor46369Form105.verified
end Cofactor46369
