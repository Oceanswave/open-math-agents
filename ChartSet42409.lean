import LinearChartForms
import Form42409x60
namespace Cofactor42409
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1197473229) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42409^2) : False := by
  apply PowerfulCofactorCharts.exclude 42409 1197473229 206 [(-35209,23640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42409Form60.verified
end Cofactor42409
