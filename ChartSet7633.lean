import Form7633x8
import Form7633x48
namespace Cofactor7633
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3756421574) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7633^2) : False := by
  apply PowerfulCofactorCharts.exclude 7633 3756421574 88 [(-7505,1392),(-3025,7008)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor7633Form8.verified
  · exact Cofactor7633Form48.verified
end Cofactor7633
