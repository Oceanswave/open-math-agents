import Form4561x31
namespace Cofactor4561
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5294981571) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4561^2) : False := by
  apply PowerfulCofactorCharts.exclude 4561 5294981571 68 [(-2639,3720)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4561Form31.verified
end Cofactor4561
