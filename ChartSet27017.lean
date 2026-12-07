import LinearChartForms
import Form27017x11
namespace Cofactor27017
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1617383789) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27017^2) : False := by
  apply PowerfulCofactorCharts.exclude 27017 1617383789 165 [(-26775,3608)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor27017Form11.verified
end Cofactor27017
