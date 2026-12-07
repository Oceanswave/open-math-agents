import LinearChartForms
import Form29137x24
namespace Cofactor29137
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1537946678) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29137^2) : False := by
  apply PowerfulCofactorCharts.exclude 29137 1537946678 171 [(-27985,8112)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor29137Form24.verified
end Cofactor29137
