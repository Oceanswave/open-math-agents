import LinearChartForms
import Form37097x101
namespace Cofactor37097
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1309218020) (cop : x.Coprime y) (eq : x^4+y^4=b^3*37097^2) : False := by
  apply PowerfulCofactorCharts.exclude 37097 1309218020 193 [(-16695,33128)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor37097Form101.verified
end Cofactor37097
