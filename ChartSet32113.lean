import LinearChartForms
import Form32113x28
import Form32113x108
namespace Cofactor32113
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1441397999) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32113^2) : False := by
  apply PowerfulCofactorCharts.exclude 32113 1441397999 180 [(-30545,9912),(-8785,30888)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor32113Form28.verified
  · exact Cofactor32113Form108.verified
end Cofactor32113
