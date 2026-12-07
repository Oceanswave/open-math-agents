import Form11441x25
import Form11441x71
namespace Cofactor11441
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2868105863) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11441^2) : False := by
  apply PowerfulCofactorCharts.exclude 11441 2868105863 107 [(-10191,5200),(-1359,11360)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor11441Form25.verified
  · exact Cofactor11441Form71.verified
end Cofactor11441
