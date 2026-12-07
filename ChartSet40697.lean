import LinearChartForms
import Form40697x136
namespace Cofactor40697
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1230824796) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40697^2) : False := by
  apply PowerfulCofactorCharts.exclude 40697 1230824796 202 [(-3705,40528)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor40697Form136.verified
end Cofactor40697
