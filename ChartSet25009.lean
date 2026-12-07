import LinearChartForms
import Form25009x40
import Form25009x103
namespace Cofactor25009
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1702839111) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25009^2) : False := by
  apply PowerfulCofactorCharts.exclude 25009 1702839111 159 [(-21809,12240),(-3791,24720)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor25009Form40.verified
  · exact Cofactor25009Form103.verified
end Cofactor25009
