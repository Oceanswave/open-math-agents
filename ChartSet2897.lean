import Form2897x31
namespace Cofactor2897
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7165923556) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2897^2) : False := by
  apply PowerfulCofactorCharts.exclude 2897 7165923556 54 [(-975,2728)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2897Form31.verified
end Cofactor2897
