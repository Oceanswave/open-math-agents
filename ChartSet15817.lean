import LinearChartForms
import Form15817x21
namespace Cofactor15817
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2311116073) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15817^2) : False := by
  apply PowerfulCofactorCharts.exclude 15817 2311116073 126 [(-14935,5208)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15817Form21.verified
end Cofactor15817
