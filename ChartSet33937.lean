import LinearChartForms
import Form33937x9
namespace Cofactor33937
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1389277073) (cop : x.Coprime y) (eq : x^4+y^4=b^3*33937^2) : False := by
  apply PowerfulCofactorCharts.exclude 33937 1389277073 185 [(-33775,3312)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor33937Form9.verified
end Cofactor33937
