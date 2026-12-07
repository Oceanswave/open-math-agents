import LinearChartForms
import Form25057x81
namespace Cofactor25057
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1700663741) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25057^2) : False := by
  apply PowerfulCofactorCharts.exclude 25057 1700663741 159 [(-11935,22032)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25057Form81.verified
end Cofactor25057
