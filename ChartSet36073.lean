import LinearChartForms
import Form36073x27
namespace Cofactor36073
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1333878666) (cop : x.Coprime y) (eq : x^4+y^4=b^3*36073^2) : False := by
  apply PowerfulCofactorCharts.exclude 36073 1333878666 190 [(-34615,10152)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor36073Form27.verified
end Cofactor36073
