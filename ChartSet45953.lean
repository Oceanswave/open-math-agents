import LinearChartForms
import Form45953x103
namespace Cofactor45953
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1135085532) (cop : x.Coprime y) (eq : x^4+y^4=b^3*45953^2) : False := by
  apply PowerfulCofactorCharts.exclude 45953 1135085532 215 [(-24735,38728)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor45953Form103.verified
end Cofactor45953
