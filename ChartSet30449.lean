import LinearChartForms
import Form30449x100
namespace Cofactor30449
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1493444696) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30449^2) : False := by
  apply PowerfulCofactorCharts.exclude 30449 1493444696 175 [(-10449,28600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor30449Form100.verified
end Cofactor30449
