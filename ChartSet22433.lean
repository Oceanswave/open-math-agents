import LinearChartForms
import Form22433x23
namespace Cofactor22433
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1830822594) (cop : x.Coprime y) (eq : x^4+y^4=b^3*22433^2) : False := by
  apply PowerfulCofactorCharts.exclude 22433 1830822594 150 [(-21375,6808)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor22433Form23.verified
end Cofactor22433
