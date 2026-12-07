import LinearChartForms
import Form29257x4
import Form29257x84
namespace Cofactor29257
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1533738454) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29257^2) : False := by
  apply PowerfulCofactorCharts.exclude 29257 1533738454 172 [(-29225,1368),(-15145,25032)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor29257Form4.verified
  · exact Cofactor29257Form84.verified
end Cofactor29257
