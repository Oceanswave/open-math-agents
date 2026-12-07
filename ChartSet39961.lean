import LinearChartForms
import Form39961x44
import Form39961x125
namespace Cofactor39961
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1245891633) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39961^2) : False := by
  apply PowerfulCofactorCharts.exclude 39961 1245891633 200 [(-36089,17160),(-8711,39000)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor39961Form44.verified
  · exact Cofactor39961Form125.verified
end Cofactor39961
