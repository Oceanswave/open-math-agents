import Form2633x28
namespace Cofactor2633
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7637254476) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2633^2) : False := by
  apply PowerfulCofactorCharts.exclude 2633 7637254476 52 [(-1065,2408)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2633Form28.verified
end Cofactor2633
