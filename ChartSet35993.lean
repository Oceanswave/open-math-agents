import LinearChartForms
import Form35993x32
namespace Cofactor35993
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1335854435) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35993^2) : False := by
  apply PowerfulCofactorCharts.exclude 35993 1335854435 190 [(-33945,11968)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor35993Form32.verified
end Cofactor35993
