import LinearChartForms
import Form46633x108
namespace Cofactor46633
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1124024034) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46633^2) : False := by
  apply PowerfulCofactorCharts.exclude 46633 1124024034 216 [(-23305,40392)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor46633Form108.verified
end Cofactor46633
