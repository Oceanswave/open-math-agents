import LinearChartForms
import Form15737x19
namespace Cofactor15737
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2318941918) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15737^2) : False := by
  apply PowerfulCofactorCharts.exclude 15737 2318941918 126 [(-15015,4712)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15737Form19.verified
end Cofactor15737
