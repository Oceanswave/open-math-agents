import Form6953x8
import Form6953x32
namespace Cofactor6953
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3997511129) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6953^2) : False := by
  apply PowerfulCofactorCharts.exclude 6953 3997511129 84 [(-6825,1328),(-4905,4928)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor6953Form8.verified
  · exact Cofactor6953Form32.verified
end Cofactor6953
