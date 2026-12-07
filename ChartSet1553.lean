import Form1553x23
namespace Cofactor1553
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 10859009105) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1553^2) : False := by
  apply PowerfulCofactorCharts.exclude 1553 10859009105 40 [(-495,1472)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1553Form23.verified
end Cofactor1553
