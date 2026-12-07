import LinearChartForms
import Form27953x8
namespace Cofactor27953
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1581074076) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27953^2) : False := by
  apply PowerfulCofactorCharts.exclude 27953 1581074076 168 [(-27825,2672)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor27953Form8.verified
end Cofactor27953
