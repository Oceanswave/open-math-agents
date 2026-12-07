import LinearChartForms
import Form43969x63
namespace Cofactor43969
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1168979177) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43969^2) : False := by
  apply PowerfulCofactorCharts.exclude 43969 1168979177 210 [(-36031,25200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor43969Form63.verified
end Cofactor43969
