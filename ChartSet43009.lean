import LinearChartForms
import Form43009x103
import Form43009x140
namespace Cofactor43009
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1186310218) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43009^2) : False := by
  apply PowerfulCofactorCharts.exclude 43009 1186310218 208 [(-21791,37080),(-3809,42840)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor43009Form103.verified
  · exact Cofactor43009Form140.verified
end Cofactor43009
