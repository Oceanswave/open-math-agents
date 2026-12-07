import LinearChartForms
import Form45121x135
namespace Cofactor45121
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1148996459) (cop : x.Coprime y) (eq : x^4+y^4=b^3*45121^2) : False := by
  apply PowerfulCofactorCharts.exclude 45121 1148996459 213 [(-8671,44280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor45121Form135.verified
end Cofactor45121
