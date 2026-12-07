import LinearChartForms
import Form32537x124
namespace Cofactor32537
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1428848433) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32537^2) : False := by
  apply PowerfulCofactorCharts.exclude 32537 1428848433 181 [(-1785,32488)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor32537Form124.verified
end Cofactor32537
