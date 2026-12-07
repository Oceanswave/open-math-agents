import LinearChartForms
import Form21937x81
namespace Cofactor21937
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1858316476) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21937^2) : False := by
  apply PowerfulCofactorCharts.exclude 21937 1858316476 149 [(-8815,20088)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21937Form81.verified
end Cofactor21937
