import LinearChartForms
import Form37649x20
namespace Cofactor37649
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1296389597) (cop : x.Coprime y) (eq : x^4+y^4=b^3*37649^2) : False := by
  apply PowerfulCofactorCharts.exclude 37649 1296389597 195 [(-36849,7720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor37649Form20.verified
end Cofactor37649
