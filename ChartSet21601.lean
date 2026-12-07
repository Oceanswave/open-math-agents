import LinearChartForms
import Form21601x24
namespace Cofactor21601
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1877537398) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21601^2) : False := by
  apply PowerfulCofactorCharts.exclude 21601 1877537398 147 [(-20449,6960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21601Form24.verified
end Cofactor21601
