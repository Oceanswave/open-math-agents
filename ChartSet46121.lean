import LinearChartForms
import Form46121x40
import Form46121x64
namespace Cofactor46121
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1132327420) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46121^2) : False := by
  apply PowerfulCofactorCharts.exclude 46121 1132327420 215 [(-42921,16880),(-37929,26240)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor46121Form40.verified
  · exact Cofactor46121Form64.verified
end Cofactor46121
