import LinearChartForms
import Form38609x95
namespace Cofactor38609
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1274810011) (cop : x.Coprime y) (eq : x^4+y^4=b^3*38609^2) : False := by
  apply PowerfulCofactorCharts.exclude 38609 1274810011 197 [(-20559,32680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor38609Form95.verified
end Cofactor38609
