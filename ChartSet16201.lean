import LinearChartForms
import Form16201x24
import Form16201x80
namespace Cofactor16201
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2274451182) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16201^2) : False := by
  apply PowerfulCofactorCharts.exclude 16201 2274451182 128 [(-15049,6000),(-3401,15840)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor16201Form24.verified
  · exact Cofactor16201Form80.verified
end Cofactor16201
