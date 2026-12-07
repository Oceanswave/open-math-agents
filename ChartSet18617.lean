import LinearChartForms
import Form18617x11
namespace Cofactor18617
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2073153067) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18617^2) : False := by
  apply PowerfulCofactorCharts.exclude 18617 2073153067 137 [(-18375,2992)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18617Form11.verified
end Cofactor18617
