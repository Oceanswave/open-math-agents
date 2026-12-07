import Form697x11
import Form697x16
namespace Cofactor697
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 18524620330) (cop : x.Coprime y) (eq : x^4+y^4=b^3*697^2) : False := by
  apply PowerfulCofactorCharts.exclude 697 18524620330 27 [(-455,528),(-185,672)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor697Form11.verified
  · exact Cofactor697Form16.verified
end Cofactor697
