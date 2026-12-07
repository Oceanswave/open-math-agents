import LinearChartForms
import Form39889x55
import Form39889x80
namespace Cofactor39889
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1247390412) (cop : x.Coprime y) (eq : x^4+y^4=b^3*39889^2) : False := by
  apply PowerfulCofactorCharts.exclude 39889 1247390412 200 [(-33839,21120),(-27089,29280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor39889Form55.verified
  · exact Cofactor39889Form80.verified
end Cofactor39889
