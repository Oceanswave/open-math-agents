import LinearChartForms
import Form30841x40
namespace Cofactor30841
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1480762929) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30841^2) : False := by
  apply PowerfulCofactorCharts.exclude 30841 1480762929 176 [(-27641,13680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor30841Form40.verified
end Cofactor30841
