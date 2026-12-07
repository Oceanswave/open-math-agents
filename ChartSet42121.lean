import LinearChartForms
import Form42121x64
import Form42121x80
namespace Cofactor42121
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1202925465) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42121^2) : False := by
  apply PowerfulCofactorCharts.exclude 42121 1202925465 206 [(-33929,24960),(-29321,30240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor42121Form64.verified
  · exact Cofactor42121Form80.verified
end Cofactor42121
