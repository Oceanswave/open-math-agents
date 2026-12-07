import LinearChartForms
import Form37561x115
namespace Cofactor37561
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1298413643) (cop : x.Coprime y) (eq : x^4+y^4=b^3*37561^2) : False := by
  apply PowerfulCofactorCharts.exclude 37561 1298413643 194 [(-11111,35880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor37561Form115.verified
end Cofactor37561
