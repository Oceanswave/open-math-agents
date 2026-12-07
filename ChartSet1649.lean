import Form1649x7
import Form1649x25
namespace Cofactor1649
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 10433356904) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1649^2) : False := by
  apply PowerfulCofactorCharts.exclude 1649 10433356904 41 [(-1551,560),(-399,1600)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor1649Form7.verified
  · exact Cofactor1649Form25.verified
end Cofactor1649
