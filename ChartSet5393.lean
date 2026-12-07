import Form5393x8
namespace Cofactor5393
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4735336952) (cop : x.Coprime y) (eq : x^4+y^4=b^3*5393^2) : False := by
  apply PowerfulCofactorCharts.exclude 5393 4735336952 74 [(-5265,1168)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor5393Form8.verified
end Cofactor5393
