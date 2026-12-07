import LinearChartForms
import Form19553x28
namespace Cofactor19553
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2006452583) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19553^2) : False := by
  apply PowerfulCofactorCharts.exclude 19553 2006452583 140 [(-17985,7672)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19553Form28.verified
end Cofactor19553
