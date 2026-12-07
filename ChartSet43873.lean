import LinearChartForms
import Form43873x32
import Form43873x112
namespace Cofactor43873
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1170683811) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43873^2) : False := by
  apply PowerfulCofactorCharts.exclude 43873 1170683811 210 [(-41825,13248),(-18785,39648)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor43873Form32.verified
  · exact Cofactor43873Form112.verified
end Cofactor43873
