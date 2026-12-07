import LinearChartForms
import Form25841x79
namespace Cofactor25841
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1666089358) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25841^2) : False := by
  apply PowerfulCofactorCharts.exclude 25841 1666089358 161 [(-13359,22120)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25841Form79.verified
end Cofactor25841
