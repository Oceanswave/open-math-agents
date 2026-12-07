import Form7769x5
import Form7769x37
namespace Cofactor7769
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3712454048) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7769^2) : False := by
  apply PowerfulCofactorCharts.exclude 7769 3712454048 89 [(-7719,880),(-5031,5920)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor7769Form5.verified
  · exact Cofactor7769Form37.verified
end Cofactor7769
