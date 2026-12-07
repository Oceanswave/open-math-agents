import LinearChartForms
import Form37361x56
namespace Cofactor37361
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1303043276) (cop : x.Coprime y) (eq : x^4+y^4=b^3*37361^2) : False := by
  apply PowerfulCofactorCharts.exclude 37361 1303043276 194 [(-31089,20720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor37361Form56.verified
end Cofactor37361
