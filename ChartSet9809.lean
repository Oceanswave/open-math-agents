import Form9809x20
import Form9809x28
namespace Cofactor9809
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3178005745) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9809^2) : False := by
  apply PowerfulCofactorCharts.exclude 9809 3178005745 100 [(-9009,3880),(-8241,5320)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor9809Form20.verified
  · exact Cofactor9809Form28.verified
end Cofactor9809
