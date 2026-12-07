import Form5273x28
namespace Cofactor5273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4806909955) (cop : x.Coprime y) (eq : x^4+y^4=b^3*5273^2) : False := by
  apply PowerfulCofactorCharts.exclude 5273 4806909955 73 [(-3705,3752)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor5273Form28.verified
end Cofactor5273
