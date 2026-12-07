import LinearChartForms
import Form41257x96
namespace Cofactor41257
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1219661750) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41257^2) : False := by
  apply PowerfulCofactorCharts.exclude 41257 1219661750 204 [(-22825,34368)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41257Form96.verified
end Cofactor41257
