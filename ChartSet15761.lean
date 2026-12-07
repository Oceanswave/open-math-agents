import LinearChartForms
import Form15761x40
namespace Cofactor15761
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2316587214) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15761^2) : False := by
  apply PowerfulCofactorCharts.exclude 15761 2316587214 126 [(-12561,9520)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15761Form40.verified
end Cofactor15761
