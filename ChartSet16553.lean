import Form16553x13
namespace Cofactor16553
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2242091631) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16553^2) : False := by
  apply PowerfulCofactorCharts.exclude 16553 2242091631 129 [(-16215,3328)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor16553Form13.verified
end Cofactor16553
