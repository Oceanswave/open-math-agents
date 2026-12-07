import LinearChartForms
import Form38833x103
namespace Cofactor38833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1269902971) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38833^2) : False := by
  apply PowerfulCofactorCharts.exclude 38833 1269902971 198 [(-17615,34608)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor38833Form103.verified
end Cofactor38833
