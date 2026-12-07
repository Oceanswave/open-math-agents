import LinearChartForms
import Form41497x76
import Form41497x131
namespace Cofactor41497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1214954555) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41497^2) : False := by
  apply PowerfulCofactorCharts.exclude 41497 1214954555 204 [(-29945,28728),(-7175,40872)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor41497Form76.verified
  · exact Cofactor41497Form131.verified
end Cofactor41497
