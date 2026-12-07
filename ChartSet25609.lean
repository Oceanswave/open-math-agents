import LinearChartForms
import Form25609x3
namespace Cofactor25609
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1676136644) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25609^2) : False := by
  apply PowerfulCofactorCharts.exclude 25609 1676136644 161 [(-25591,960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25609Form3.verified
end Cofactor25609
