import LinearChartForms
import Form31921x36
import Form31921x111
namespace Cofactor31921
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1447172081) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31921^2) : False := by
  apply PowerfulCofactorCharts.exclude 31921 1447172081 179 [(-29329,12600),(-7279,31080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor31921Form36.verified
  · exact Cofactor31921Form111.verified
end Cofactor31921
