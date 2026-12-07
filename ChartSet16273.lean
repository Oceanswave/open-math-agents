import LinearChartForms
import Form16273x12
namespace Cofactor16273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2267737341) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16273^2) : False := by
  apply PowerfulCofactorCharts.exclude 16273 2267737341 128 [(-15985,3048)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor16273Form12.verified
end Cofactor16273
