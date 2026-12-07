import Form6689x17
namespace Cofactor6689
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4102013044) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6689^2) : False := by
  apply PowerfulCofactorCharts.exclude 6689 4102013044 82 [(-6111,2720)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6689Form17.verified
end Cofactor6689
