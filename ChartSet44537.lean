import LinearChartForms
import Form44537x4
namespace Cofactor44537
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1159018926) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44537^2) : False := by
  apply PowerfulCofactorCharts.exclude 44537 1159018926 212 [(-44505,1688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor44537Form4.verified
end Cofactor44537
