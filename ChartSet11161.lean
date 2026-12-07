import Form11161x69
namespace Cofactor11161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2915876297) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11161^2) : False := by
  apply PowerfulCofactorCharts.exclude 11161 2915876297 106 [(-1639,11040)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor11161Form69.verified
end Cofactor11161
