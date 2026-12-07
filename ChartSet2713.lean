import Form2713x3
namespace Cofactor2713
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7486370306) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2713^2) : False := by
  apply PowerfulCofactorCharts.exclude 2713 7486370306 53 [(-2695,312)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2713Form3.verified
end Cofactor2713
