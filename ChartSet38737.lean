import LinearChartForms
import Form38737x116
namespace Cofactor38737
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1272000197) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38737^2) : False := by
  apply PowerfulCofactorCharts.exclude 38737 1272000197 197 [(-11825,36888)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor38737Form116.verified
end Cofactor38737
