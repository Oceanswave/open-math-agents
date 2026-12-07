import LinearChartForms
import Form14369x40
namespace Cofactor14369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2463883322) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14369^2) : False := by
  apply PowerfulCofactorCharts.exclude 14369 2463883322 120 [(-11169,9040)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor14369Form40.verified
end Cofactor14369
