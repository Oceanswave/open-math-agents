import Form8089x60
namespace Cofactor8089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3613887349) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8089^2) : False := by
  apply PowerfulCofactorCharts.exclude 8089 3613887349 90 [(-889,8040)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor8089Form60.verified
end Cofactor8089
