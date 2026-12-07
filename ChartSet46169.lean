import LinearChartForms
import Form46169x35
import Form46169x140
namespace Cofactor46169
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1131542461) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46169^2) : False := by
  apply PowerfulCofactorCharts.exclude 46169 1131542461 215 [(-43719,14840),(-6969,45640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor46169Form35.verified
  · exact Cofactor46169Form140.verified
end Cofactor46169
