import LinearChartForms
import Form29201x80
namespace Cofactor29201
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1535698705) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29201^2) : False := by
  apply PowerfulCofactorCharts.exclude 29201 1535698705 171 [(-16401,24160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor29201Form80.verified
end Cofactor29201
