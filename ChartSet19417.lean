import LinearChartForms
import Form19417x96
namespace Cofactor19417
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2015810705) (cop : x.Coprime y) (eq : x^4+y^4=b^3*19417^2) : False := by
  apply PowerfulCofactorCharts.exclude 19417 2015810705 140 [(-985,19392)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor19417Form96.verified
end Cofactor19417
