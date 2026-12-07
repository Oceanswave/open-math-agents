import LinearChartForms
import Form28433x73
namespace Cofactor28433
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1563229388) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28433^2) : False := by
  apply PowerfulCofactorCharts.exclude 28433 1563229388 169 [(-17775,22192)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor28433Form73.verified
end Cofactor28433
