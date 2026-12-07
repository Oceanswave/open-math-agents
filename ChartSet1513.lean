import Form1513x12
import Form1513x27
namespace Cofactor1513
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 11049565883) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1513^2) : False := by
  apply PowerfulCofactorCharts.exclude 1513 11049565883 39 [(-1225,888),(-55,1512)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor1513Form12.verified
  · exact Cofactor1513Form27.verified
end Cofactor1513
