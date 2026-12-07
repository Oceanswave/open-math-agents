import Form16769x65
import Form16769x88
namespace Cofactor16769
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2222796604) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16769^2) : False := by
  apply PowerfulCofactorCharts.exclude 16769 2222796604 130 [(-8319,14560),(-1281,16720)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor16769Form65.verified
  · exact Cofactor16769Form88.verified
end Cofactor16769
