import LinearChartForms
import Form15601x15
namespace Cofactor15601
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2332399161) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15601^2) : False := by
  apply PowerfulCofactorCharts.exclude 15601 2332399161 125 [(-15151,3720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15601Form15.verified
end Cofactor15601
