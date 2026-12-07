import LinearChartForms
import Form43201x60
namespace Cofactor43201
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1182792697) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43201^2) : False := by
  apply PowerfulCofactorCharts.exclude 43201 1182792697 208 [(-36001,23880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor43201Form60.verified
end Cofactor43201
