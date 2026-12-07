import LinearChartForms
import Form44633x37
namespace Cofactor44633
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1157356393) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44633^2) : False := by
  apply PowerfulCofactorCharts.exclude 44633 1157356393 212 [(-41895,15392)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor44633Form37.verified
end Cofactor44633
