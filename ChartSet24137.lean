import LinearChartForms
import Form24137x44
namespace Cofactor24137
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1743608486) (cop : x.Coprime y) (eq : x^4+y^4=b^3*24137^2) : False := by
  apply PowerfulCofactorCharts.exclude 24137 1743608486 156 [(-20265,13112)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor24137Form44.verified
end Cofactor24137
