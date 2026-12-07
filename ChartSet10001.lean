import Form10001x1
import Form10001x65
namespace Cofactor10001
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3137200071) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10001^2) : False := by
  apply PowerfulCofactorCharts.exclude 10001 3137200071 101 [(-9999,200),(-1551,9880)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor10001Form1.verified
  · exact Cofactor10001Form65.verified
end Cofactor10001
