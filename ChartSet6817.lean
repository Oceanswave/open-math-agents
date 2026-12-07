import Form6817x16
import Form6817x24
namespace Cofactor6817
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4050503126) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6817^2) : False := by
  apply PowerfulCofactorCharts.exclude 6817 4050503126 83 [(-6305,2592),(-5665,3792)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor6817Form16.verified
  · exact Cofactor6817Form24.verified
end Cofactor6817
