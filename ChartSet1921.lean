import Form1921x20
import Form1921x25
namespace Cofactor1921
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 9423659621) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1921^2) : False := by
  apply PowerfulCofactorCharts.exclude 1921 9423659621 44 [(-1121,1560),(-671,1800)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor1921Form20.verified
  · exact Cofactor1921Form25.verified
end Cofactor1921
