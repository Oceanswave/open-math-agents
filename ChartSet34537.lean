import LinearChartForms
import Form34537x101
namespace Cofactor34537
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1373139817) (cop : x.Coprime y) (eq : x^4+y^4=b^3*34537^2) : False := by
  apply PowerfulCofactorCharts.exclude 34537 1373139817 186 [(-14135,31512)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor34537Form101.verified
end Cofactor34537
