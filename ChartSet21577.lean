import LinearChartForms
import Form21577x29
namespace Cofactor21577
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1878929391) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21577^2) : False := by
  apply PowerfulCofactorCharts.exclude 21577 1878929391 147 [(-19895,8352)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21577Form29.verified
end Cofactor21577
