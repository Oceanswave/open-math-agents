import LinearChartForms
import Form20513x8
import Form20513x88
namespace Cofactor20513
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1943353086) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20513^2) : False := by
  apply PowerfulCofactorCharts.exclude 20513 1943353086 144 [(-20385,2288),(-5025,19888)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor20513Form8.verified
  · exact Cofactor20513Form88.verified
end Cofactor20513
