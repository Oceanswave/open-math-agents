import LinearChartForms
import Form41369x37
import Form41369x80
namespace Cofactor41369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1217459396) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41369^2) : False := by
  apply PowerfulCofactorCharts.exclude 41369 1217459396 204 [(-38631,14800),(-28569,29920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor41369Form37.verified
  · exact Cofactor41369Form80.verified
end Cofactor41369
