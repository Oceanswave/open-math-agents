import Form18217x69
namespace Cofactor18217
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2103390600) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18217^2) : False := by
  apply PowerfulCofactorCharts.exclude 18217 2103390600 135 [(-8695,16008)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18217Form69.verified
end Cofactor18217
