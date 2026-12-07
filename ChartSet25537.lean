import LinearChartForms
import Form25537x16
namespace Cofactor25537
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1679285675) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25537^2) : False := by
  apply PowerfulCofactorCharts.exclude 25537 1679285675 160 [(-25025,5088)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25537Form16.verified
end Cofactor25537
