import LinearChartForms
import Form28537x96
namespace Cofactor28537
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1559429064) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28537^2) : False := by
  apply PowerfulCofactorCharts.exclude 28537 1559429064 169 [(-10105,26688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor28537Form96.verified
end Cofactor28537
