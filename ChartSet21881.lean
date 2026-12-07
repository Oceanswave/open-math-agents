import LinearChartForms
import Form21881x100
namespace Cofactor21881
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1861485783) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21881^2) : False := by
  apply PowerfulCofactorCharts.exclude 21881 1861485783 148 [(-1881,21800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21881Form100.verified
end Cofactor21881
