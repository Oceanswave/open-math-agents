import LinearChartForms
import Form21233x28
import Form21233x92
namespace Cofactor21233
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1899168920) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21233^2) : False := by
  apply PowerfulCofactorCharts.exclude 21233 1899168920 146 [(-19665,8008),(-4305,20792)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor21233Form28.verified
  · exact Cofactor21233Form92.verified
end Cofactor21233
