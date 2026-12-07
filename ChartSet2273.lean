import Form2273x8
namespace Cofactor2273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8423738515) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2273^2) : False := by
  apply PowerfulCofactorCharts.exclude 2273 8423738515 48 [(-2145,752)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2273Form8.verified
end Cofactor2273
