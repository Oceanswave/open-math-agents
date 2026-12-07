import LinearChartForms
import Form27217x36
import Form27217x44
namespace Cofactor27217
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1609450653) (cop : x.Coprime y) (eq : x^4+y^4=b^3*27217^2) : False := by
  apply PowerfulCofactorCharts.exclude 27217 1609450653 165 [(-24625,11592),(-23345,13992)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor27217Form36.verified
  · exact Cofactor27217Form44.verified
end Cofactor27217
