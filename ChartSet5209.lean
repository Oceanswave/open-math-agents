import Form5209x5
namespace Cofactor5209
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4846202933) (cop : x.Coprime y) (eq : x^4+y^4=b^3*5209^2) : False := by
  apply PowerfulCofactorCharts.exclude 5209 4846202933 73 [(-5159,720)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor5209Form5.verified
end Cofactor5209
