import LinearChartForms
import Form15161x44
namespace Cofactor15161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2377310650) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15161^2) : False := by
  apply PowerfulCofactorCharts.exclude 15161 2377310650 124 [(-11289,10120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15161Form44.verified
end Cofactor15161
