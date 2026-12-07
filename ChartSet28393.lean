import LinearChartForms
import Form28393x13
namespace Cofactor28393
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1564697226) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28393^2) : False := by
  apply PowerfulCofactorCharts.exclude 28393 1564697226 169 [(-28055,4368)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor28393Form13.verified
end Cofactor28393
