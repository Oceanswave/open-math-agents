import LinearChartForms
import Form28513x17
namespace Cofactor28513
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1560304011) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28513^2) : False := by
  apply PowerfulCofactorCharts.exclude 28513 1560304011 169 [(-27935,5712)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor28513Form17.verified
end Cofactor28513
