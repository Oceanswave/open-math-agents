import LinearChartForms
import Form19793x32
namespace Cofactor19793
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1990200134) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19793^2) : False := by
  apply PowerfulCofactorCharts.exclude 19793 1990200134 141 [(-17745,8768)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19793Form32.verified
end Cofactor19793
