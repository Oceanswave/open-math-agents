import LinearChartForms
import Form31609x45
import Form31609x100
namespace Cofactor31609
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1456679461) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31609^2) : False := by
  apply PowerfulCofactorCharts.exclude 31609 1456679461 178 [(-27559,15480),(-11609,29400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor31609Form45.verified
  · exact Cofactor31609Form100.verified
end Cofactor31609
