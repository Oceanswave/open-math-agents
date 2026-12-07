import LinearChartForms
import Form31201x15
import Form31201x24
namespace Cofactor31201
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1469350794) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31201^2) : False := by
  apply PowerfulCofactorCharts.exclude 31201 1469350794 177 [(-30751,5280),(-30049,8400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor31201Form15.verified
  · exact Cofactor31201Form24.verified
end Cofactor31201
