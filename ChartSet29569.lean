import LinearChartForms
import Form29569x63
namespace Cofactor29569
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1522930471) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29569^2) : False := by
  apply PowerfulCofactorCharts.exclude 29569 1522930471 172 [(-21631,20160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor29569Form63.verified
end Cofactor29569
