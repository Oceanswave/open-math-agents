import LinearChartForms
import Form45713x92
import Form45713x127
namespace Cofactor45713
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1139054975) (cop : x.Coprime y) (eq : x^4+y^4=b^3*45713^2) : False := by
  apply PowerfulCofactorCharts.exclude 45713 1139054975 214 [(-28785,35512),(-13455,43688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor45713Form92.verified
  · exact Cofactor45713Form127.verified
end Cofactor45713
