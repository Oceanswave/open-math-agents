import Form11777x31
namespace Cofactor11777
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2813291394) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11777^2) : False := by
  apply PowerfulCofactorCharts.exclude 11777 2813291394 109 [(-9855,6448)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor11777Form31.verified
end Cofactor11777
