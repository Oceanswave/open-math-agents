import LinearChartForms
import Form32353x32
namespace Cofactor32353
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1434260801) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32353^2) : False := by
  apply PowerfulCofactorCharts.exclude 32353 1434260801 180 [(-30305,11328)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor32353Form32.verified
end Cofactor32353
