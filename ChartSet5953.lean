import Form5953x52
namespace Cofactor5953
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4433505443) (cop : x.Coprime y) (eq : x^4+y^4=b^3*5953^2) : False := by
  apply PowerfulCofactorCharts.exclude 5953 4433505443 78 [(-545,5928)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor5953Form52.verified
end Cofactor5953
