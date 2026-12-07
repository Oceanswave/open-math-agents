import LinearChartForms
import Form27233x73
import Form27233x92
namespace Cofactor27233
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1608820199) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27233^2) : False := by
  apply PowerfulCofactorCharts.exclude 27233 1608820199 166 [(-16575,21608),(-10305,25208)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor27233Form73.verified
  · exact Cofactor27233Form92.verified
end Cofactor27233
