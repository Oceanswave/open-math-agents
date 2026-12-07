import LinearChartForms
import Form23609x85
namespace Cofactor23609
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1769508988) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23609^2) : False := by
  apply PowerfulCofactorCharts.exclude 23609 1769508988 154 [(-9159,21760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23609Form85.verified
end Cofactor23609
