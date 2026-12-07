import Form5881x16
namespace Cofactor5881
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4469617734) (cop : x.Coprime y) (eq : x^4+y^4=b^3*5881^2) : False := by
  apply PowerfulCofactorCharts.exclude 5881 4469617734 77 [(-5369,2400)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor5881Form16.verified
end Cofactor5881
