import LinearChartForms
import Form35513x13
import Form35513x77
namespace Cofactor35513
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1347864578) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35513^2) : False := by
  apply PowerfulCofactorCharts.exclude 35513 1347864578 189 [(-35175,4888),(-23655,26488)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor35513Form13.verified
  · exact Cofactor35513Form77.verified
end Cofactor35513
