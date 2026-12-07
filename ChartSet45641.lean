import LinearChartForms
import Form45641x85
namespace Cofactor45641
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1140252588) (cop : x.Coprime y) (eq : x^4+y^4=b^3*45641^2) : False := by
  apply PowerfulCofactorCharts.exclude 45641 1140252588 214 [(-31191,33320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor45641Form85.verified
end Cofactor45641
