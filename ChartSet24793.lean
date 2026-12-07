import LinearChartForms
import Form24793x12
namespace Cofactor24793
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1712715050) (cop : x.Coprime y) (eq : x^4+y^4=b^3*24793^2) : False := by
  apply PowerfulCofactorCharts.exclude 24793 1712715050 158 [(-24505,3768)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor24793Form12.verified
end Cofactor24793
