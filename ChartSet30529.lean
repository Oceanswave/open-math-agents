import LinearChartForms
import Form30529x120
namespace Cofactor30529
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1490834548) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30529^2) : False := by
  apply PowerfulCofactorCharts.exclude 30529 1490834548 175 [(-1729,30480)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor30529Form120.verified
end Cofactor30529
