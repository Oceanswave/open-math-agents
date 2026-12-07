import Form11633x32
namespace Cofactor11633
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2836460123) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11633^2) : False := by
  apply PowerfulCofactorCharts.exclude 11633 2836460123 108 [(-9585,6592)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor11633Form32.verified
end Cofactor11633
