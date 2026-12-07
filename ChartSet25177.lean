import LinearChartForms
import Form25177x29
import Form25177x99
namespace Cofactor25177
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1695255574) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25177^2) : False := by
  apply PowerfulCofactorCharts.exclude 25177 1695255574 159 [(-23495,9048),(-5575,24552)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor25177Form29.verified
  · exact Cofactor25177Form99.verified
end Cofactor25177
