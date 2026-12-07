import LinearChartForms
import Form15793x57
import Form15793x72
namespace Cofactor15793
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2313456888) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15793^2) : False := by
  apply PowerfulCofactorCharts.exclude 15793 2313456888 126 [(-9295,12768),(-5425,14832)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor15793Form57.verified
  · exact Cofactor15793Form72.verified
end Cofactor15793
