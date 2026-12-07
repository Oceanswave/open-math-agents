import Form3089x8
namespace Cofactor3089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6865822352) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3089^2) : False := by
  apply PowerfulCofactorCharts.exclude 3089 6865822352 56 [(-2961,880)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3089Form8.verified
end Cofactor3089
