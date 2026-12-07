import LinearChartForms
import Form23041x80
namespace Cofactor23041
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1798471742) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23041^2) : False := by
  apply PowerfulCofactorCharts.exclude 23041 1798471742 152 [(-10241,20640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23041Form80.verified
end Cofactor23041
