import Form3281x16
import Form3281x40
namespace Cofactor3281
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6595286724) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3281^2) : False := by
  apply PowerfulCofactorCharts.exclude 3281 6595286724 58 [(-2769,1760),(-81,3280)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor3281Form16.verified
  · exact Cofactor3281Form40.verified
end Cofactor3281
