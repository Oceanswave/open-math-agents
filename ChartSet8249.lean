import Form8249x32
import Form8249x43
namespace Cofactor8249
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3567004293) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8249^2) : False := by
  apply PowerfulCofactorCharts.exclude 8249 3567004293 91 [(-6201,5440),(-4551,6880)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor8249Form32.verified
  · exact Cofactor8249Form43.verified
end Cofactor8249
