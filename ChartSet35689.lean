import LinearChartForms
import Form35689x92
import Form35689x108
namespace Cofactor35689
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1343429606) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35689^2) : False := by
  apply PowerfulCofactorCharts.exclude 35689 1343429606 189 [(-18761,30360),(-12361,33480)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor35689Form92.verified
  · exact Cofactor35689Form108.verified
end Cofactor35689
