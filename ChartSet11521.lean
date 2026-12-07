import Form11521x39
import Form11521x60
namespace Cofactor11521
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2854813334) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11521^2) : False := by
  apply PowerfulCofactorCharts.exclude 11521 2854813334 108 [(-8479,7800),(-4321,10680)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor11521Form39.verified
  · exact Cofactor11521Form60.verified
end Cofactor11521
