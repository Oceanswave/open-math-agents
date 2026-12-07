import LinearChartForms
import Form14281x84
namespace Cofactor14281
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2473994643) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14281^2) : False := by
  apply PowerfulCofactorCharts.exclude 14281 2473994643 120 [(-169,14280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor14281Form84.verified
end Cofactor14281
