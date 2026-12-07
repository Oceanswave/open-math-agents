import LinearChartForms
import Form14009x28
namespace Cofactor14009
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2505915433) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14009^2) : False := by
  apply PowerfulCofactorCharts.exclude 14009 2505915433 119 [(-12441,6440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor14009Form28.verified
end Cofactor14009
