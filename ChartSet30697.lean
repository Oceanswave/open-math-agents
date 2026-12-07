import LinearChartForms
import Form30697x104
namespace Cofactor30697
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1485390168) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30697^2) : False := by
  apply PowerfulCofactorCharts.exclude 30697 1485390168 176 [(-9065,29328)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor30697Form104.verified
end Cofactor30697
