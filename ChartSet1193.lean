import Form1193x13
namespace Cofactor1193
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 12946256441) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1193^2) : False := by
  apply PowerfulCofactorCharts.exclude 1193 12946256441 35 [(-855,832)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1193Form13.verified
end Cofactor1193
