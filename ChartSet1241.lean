import Form1241x4
import Form1241x20
namespace Cofactor1241
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 12610238874) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1241^2) : False := by
  apply PowerfulCofactorCharts.exclude 1241 12610238874 36 [(-1209,280),(-441,1160)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor1241Form4.verified
  · exact Cofactor1241Form20.verified
end Cofactor1241
