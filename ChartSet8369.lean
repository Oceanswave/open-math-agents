import Form8369x25
namespace Cofactor8369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3532824979) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8369^2) : False := by
  apply PowerfulCofactorCharts.exclude 8369 3532824979 92 [(-7119,4400)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor8369Form25.verified
end Cofactor8369
