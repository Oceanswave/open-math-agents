import LinearChartForms
import Form41809x97
namespace Cofactor41809
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1208902607) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41809^2) : False := by
  apply PowerfulCofactorCharts.exclude 41809 1208902607 205 [(-22991,34920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41809Form97.verified
end Cofactor41809
