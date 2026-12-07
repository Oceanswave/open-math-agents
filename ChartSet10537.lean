import Form10537x59
import Form10537x69
namespace Cofactor10537
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3029887576) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10537^2) : False := by
  apply PowerfulCofactorCharts.exclude 10537 3029887576 103 [(-3575,9912),(-1015,10488)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor10537Form59.verified
  · exact Cofactor10537Form69.verified
end Cofactor10537
