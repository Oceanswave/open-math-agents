import LinearChartForms
import Form33017x16
import Form33017x104
namespace Cofactor33017
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1414966293) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33017^2) : False := by
  apply PowerfulCofactorCharts.exclude 33017 1414966293 182 [(-32505,5792),(-11385,30992)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor33017Form16.verified
  · exact Cofactor33017Form104.verified
end Cofactor33017
