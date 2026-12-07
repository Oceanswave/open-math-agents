import LinearChartForms
import Form16193x8
namespace Cofactor16193
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2275200234) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16193^2) : False := by
  apply PowerfulCofactorCharts.exclude 16193 2275200234 128 [(-16065,2032)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor16193Form8.verified
end Cofactor16193
