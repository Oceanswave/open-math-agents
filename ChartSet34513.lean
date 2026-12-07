import LinearChartForms
import Form34513x32
namespace Cofactor34513
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1373776322) (cop : x.Coprime y) (eq : x^4+y^4=b^3*34513^2) : False := by
  apply PowerfulCofactorCharts.exclude 34513 1373776322 186 [(-32465,11712)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor34513Form32.verified
end Cofactor34513
