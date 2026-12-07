import LinearChartForms
import Form41177x101
namespace Cofactor41177
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1221240971) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41177^2) : False := by
  apply PowerfulCofactorCharts.exclude 41177 1221240971 203 [(-20775,35552)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41177Form101.verified
end Cofactor41177
