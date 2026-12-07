import Form2689x33
namespace Cofactor2689
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7530849460) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2689^2) : False := by
  apply PowerfulCofactorCharts.exclude 2689 7530849460 52 [(-511,2640)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2689Form33.verified
end Cofactor2689
