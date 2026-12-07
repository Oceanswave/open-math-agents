import Form6497x16
import Form6497x49
namespace Cofactor6497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4182435542) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6497^2) : False := by
  apply PowerfulCofactorCharts.exclude 6497 4182435542 81 [(-5985,2528),(-1695,6272)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor6497Form16.verified
  · exact Cofactor6497Form49.verified
end Cofactor6497
