import LinearChartForms
import Form28753x23
namespace Cofactor28753
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1551609362) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28753^2) : False := by
  apply PowerfulCofactorCharts.exclude 28753 1551609362 170 [(-27695,7728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor28753Form23.verified
end Cofactor28753
