import LinearChartForms
import Form28201x51
namespace Cofactor28201
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1571791112) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28201^2) : False := by
  apply PowerfulCofactorCharts.exclude 28201 1571791112 168 [(-22999,16320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor28201Form51.verified
end Cofactor28201
