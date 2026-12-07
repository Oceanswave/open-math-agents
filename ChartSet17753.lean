import Form17753x8
import Form17753x37
namespace Cofactor17753
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2139882854) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17753^2) : False := by
  apply PowerfulCofactorCharts.exclude 17753 2139882854 134 [(-17625,2128),(-15015,9472)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor17753Form8.verified
  · exact Cofactor17753Form37.verified
end Cofactor17753
