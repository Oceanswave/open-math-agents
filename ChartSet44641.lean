import LinearChartForms
import Form44641x55
namespace Cofactor44641
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1157218118) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44641^2) : False := by
  apply PowerfulCofactorCharts.exclude 44641 1157218118 212 [(-38591,22440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor44641Form55.verified
end Cofactor44641
