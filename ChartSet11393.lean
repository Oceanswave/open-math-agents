import Form11393x28
namespace Cofactor11393
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2876155987) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11393^2) : False := by
  apply PowerfulCofactorCharts.exclude 11393 2876155987 107 [(-9825,5768)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor11393Form28.verified
end Cofactor11393
