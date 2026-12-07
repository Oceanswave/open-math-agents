import LinearChartForms
import Form14033x68
namespace Cofactor14033
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2503057450) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14033^2) : False := by
  apply PowerfulCofactorCharts.exclude 14033 2503057450 119 [(-4785,13192)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor14033Form68.verified
end Cofactor14033
