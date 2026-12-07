import LinearChartForms
import Form41537x44
import Form41537x121
namespace Cofactor41537
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1214174432) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41537^2) : False := by
  apply PowerfulCofactorCharts.exclude 41537 1214174432 204 [(-37665,17512),(-12255,39688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor41537Form44.verified
  · exact Cofactor41537Form121.verified
end Cofactor41537
