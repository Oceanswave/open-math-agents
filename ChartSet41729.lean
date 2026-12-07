import LinearChartForms
import Form41729x127
namespace Cofactor41729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1210447198) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41729^2) : False := by
  apply PowerfulCofactorCharts.exclude 41729 1210447198 205 [(-9471,40640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41729Form127.verified
end Cofactor41729
