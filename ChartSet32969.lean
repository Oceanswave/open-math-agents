import LinearChartForms
import Form32969x80
namespace Cofactor32969
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1416339339) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32969^2) : False := by
  apply PowerfulCofactorCharts.exclude 32969 1416339339 182 [(-20169,26080)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor32969Form80.verified
end Cofactor32969
