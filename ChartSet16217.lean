import LinearChartForms
import Form16217x29
namespace Cofactor16217
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2272954924) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16217^2) : False := by
  apply PowerfulCofactorCharts.exclude 16217 2272954924 128 [(-14535,7192)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor16217Form29.verified
end Cofactor16217
