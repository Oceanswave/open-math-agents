import LinearChartForms
import Form32993x112
namespace Cofactor32993
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1415652400) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32993^2) : False := by
  apply PowerfulCofactorCharts.exclude 32993 1415652400 182 [(-7905,32032)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor32993Form112.verified
end Cofactor32993
