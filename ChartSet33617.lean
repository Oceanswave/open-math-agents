import LinearChartForms
import Form33617x104
namespace Cofactor33617
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1398079491) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33617^2) : False := by
  apply PowerfulCofactorCharts.exclude 33617 1398079491 184 [(-11985,31408)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor33617Form104.verified
end Cofactor33617
