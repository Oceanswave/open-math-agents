import LinearChartForms
import Form27241x4
namespace Cofactor27241
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1608505203) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27241^2) : False := by
  apply PowerfulCofactorCharts.exclude 27241 1608505203 166 [(-27209,1320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor27241Form4.verified
end Cofactor27241
