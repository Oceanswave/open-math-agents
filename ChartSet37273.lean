import LinearChartForms
import Form37273x48
namespace Cofactor37273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1305093424) (cop : x.Coprime y) (eq : x^4+y^4=b^3*37273^2) : False := by
  apply PowerfulCofactorCharts.exclude 37273 1305093424 194 [(-32665,17952)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor37273Form48.verified
end Cofactor37273
