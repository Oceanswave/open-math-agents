import LinearChartForms
import Form32257x89
namespace Cofactor32257
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1437105059) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32257^2) : False := by
  apply PowerfulCofactorCharts.exclude 32257 1437105059 180 [(-16415,27768)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor32257Form89.verified
end Cofactor32257
