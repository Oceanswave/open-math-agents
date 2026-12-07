import LinearChartForms
import Form43609x128
namespace Cofactor43609
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1175403778) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43609^2) : False := by
  apply PowerfulCofactorCharts.exclude 43609 1175403778 209 [(-10841,42240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor43609Form128.verified
end Cofactor43609
