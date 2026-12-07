import Form6761x19
namespace Cofactor6761
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4072838697) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6761^2) : False := by
  apply PowerfulCofactorCharts.exclude 6761 4072838697 83 [(-6039,3040)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6761Form19.verified
end Cofactor6761
