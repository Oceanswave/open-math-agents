import Form7913x13
import Form7913x32
namespace Cofactor7913
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3667277078) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7913^2) : False := by
  apply PowerfulCofactorCharts.exclude 7913 3667277078 89 [(-7575,2288),(-5865,5312)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor7913Form13.verified
  · exact Cofactor7913Form32.verified
end Cofactor7913
