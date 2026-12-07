import LinearChartForms
import Form37529x125
namespace Cofactor37529
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1299151621) (cop : x.Coprime y) (eq : x^4+y^4=b^3*37529^2) : False := by
  apply PowerfulCofactorCharts.exclude 37529 1299151621 194 [(-6279,37000)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor37529Form125.verified
end Cofactor37529
