import LinearChartForms
import Form39409x72
namespace Cofactor39409
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1257498738) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39409^2) : False := by
  apply PowerfulCofactorCharts.exclude 39409 1257498738 199 [(-29041,26640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor39409Form72.verified
end Cofactor39409
