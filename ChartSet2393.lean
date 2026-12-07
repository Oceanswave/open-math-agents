import Form2393x32
namespace Cofactor2393
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8139718180) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2393^2) : False := by
  apply PowerfulCofactorCharts.exclude 2393 8139718180 49 [(-345,2368)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2393Form32.verified
end Cofactor2393
