import LinearChartForms
import Form24841x96
namespace Cofactor24841
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1710508032) (cop : x.Coprime y) (eq : x^4+y^4=b^3*24841^2) : False := by
  apply PowerfulCofactorCharts.exclude 24841 1710508032 158 [(-6409,24000)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor24841Form96.verified
end Cofactor24841
