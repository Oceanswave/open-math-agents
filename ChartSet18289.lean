import LinearChartForms
import Form18289x8
namespace Cofactor18289
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2097866563) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18289^2) : False := by
  apply PowerfulCofactorCharts.exclude 18289 2097866563 136 [(-18161,2160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18289Form8.verified
end Cofactor18289
