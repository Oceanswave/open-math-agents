import LinearChartForms
import Form43577x104
namespace Cofactor43577
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1175979132) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43577^2) : False := by
  apply PowerfulCofactorCharts.exclude 43577 1175979132 209 [(-21945,37648)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor43577Form104.verified
end Cofactor43577
