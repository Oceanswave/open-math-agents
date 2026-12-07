import LinearChartForms
import Form15929x52
import Form15929x77
namespace Cofactor15929
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2300270057) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15929^2) : False := by
  apply PowerfulCofactorCharts.exclude 15929 2300270057 127 [(-10521,11960),(-4071,15400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor15929Form52.verified
  · exact Cofactor15929Form77.verified
end Cofactor15929
