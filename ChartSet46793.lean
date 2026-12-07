import LinearChartForms
import Form46793x43
import Form46793x107
namespace Cofactor46793
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1121460310) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46793^2) : False := by
  apply PowerfulCofactorCharts.exclude 46793 1121460310 217 [(-43095,18232),(-23895,40232)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor46793Form43.verified
  · exact Cofactor46793Form107.verified
end Cofactor46793
