import LinearChartForms
import Form19249x32
namespace Cofactor19249
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2027522672) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19249^2) : False := by
  apply PowerfulCofactorCharts.exclude 19249 2027522672 139 [(-17201,8640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19249Form32.verified
end Cofactor19249
