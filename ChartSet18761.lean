import LinearChartForms
import Form18761x40
import Form18761x56
namespace Cofactor18761
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2062531130) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18761^2) : False := by
  apply PowerfulCofactorCharts.exclude 18761 2062531130 137 [(-15561,10480),(-12489,14000)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor18761Form40.verified
  · exact Cofactor18761Form56.verified
end Cofactor18761
