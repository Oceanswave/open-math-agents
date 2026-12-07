import LinearChartForms
import Form18737x64
import Form18737x89
namespace Cofactor18737
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2064292001) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18737^2) : False := by
  apply PowerfulCofactorCharts.exclude 18737 2064292001 137 [(-10545,15488),(-2895,18512)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor18737Form64.verified
  · exact Cofactor18737Form89.verified
end Cofactor18737
