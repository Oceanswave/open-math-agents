import LinearChartForms
import Form45233x17
namespace Cofactor45233
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1147099013) (cop : x.Coprime y) (eq : x^4+y^4=b^3*45233^2) : False := by
  apply PowerfulCofactorCharts.exclude 45233 1147099013 213 [(-44655,7208)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor45233Form17.verified
end Cofactor45233
