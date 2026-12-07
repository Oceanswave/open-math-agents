import LinearChartForms
import Form15233x68
namespace Cofactor15233
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2369813703) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15233^2) : False := by
  apply PowerfulCofactorCharts.exclude 15233 2369813703 124 [(-5985,14008)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15233Form68.verified
end Cofactor15233
