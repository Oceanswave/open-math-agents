import LinearChartForms
import Form42737x56
namespace Cofactor42737
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1191338414) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42737^2) : False := by
  apply PowerfulCofactorCharts.exclude 42737 1191338414 207 [(-36465,22288)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42737Form56.verified
end Cofactor42737
