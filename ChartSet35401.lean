import LinearChartForms
import Form35401x99
namespace Cofactor35401
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1350705954) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35401^2) : False := by
  apply PowerfulCofactorCharts.exclude 35401 1350705954 189 [(-15799,31680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor35401Form99.verified
end Cofactor35401
