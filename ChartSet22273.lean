import LinearChartForms
import Form22273x103
namespace Cofactor22273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1839580044) (cop : x.Coprime y) (eq : x^4+y^4=b^3*22273^2) : False := by
  apply PowerfulCofactorCharts.exclude 22273 1839580044 150 [(-1055,22248)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor22273Form103.verified
end Cofactor22273
