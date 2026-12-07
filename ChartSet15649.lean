import LinearChartForms
import Form15649x68
namespace Cofactor15649
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2327627291) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15649^2) : False := by
  apply PowerfulCofactorCharts.exclude 15649 2327627291 126 [(-6401,14280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15649Form68.verified
end Cofactor15649
