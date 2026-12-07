import Form2417x4
namespace Cofactor2417
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8085745495) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2417^2) : False := by
  apply PowerfulCofactorCharts.exclude 2417 8085745495 50 [(-2385,392)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2417Form4.verified
end Cofactor2417
