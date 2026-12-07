import LinearChartForms
import Form38201x85
namespace Cofactor38201
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1283870874) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38201^2) : False := by
  apply PowerfulCofactorCharts.exclude 38201 1283870874 196 [(-23751,29920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor38201Form85.verified
end Cofactor38201
