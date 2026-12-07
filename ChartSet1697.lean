import Form1697x4
namespace Cofactor1697
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 10235677790) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1697^2) : False := by
  apply PowerfulCofactorCharts.exclude 1697 10235677790 42 [(-1665,328)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1697Form4.verified
end Cofactor1697
