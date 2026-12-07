import LinearChartForms
import Form41761x144
namespace Cofactor41761
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1209828770) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41761^2) : False := by
  apply PowerfulCofactorCharts.exclude 41761 1209828770 205 [(-289,41760)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41761Form144.verified
end Cofactor41761
