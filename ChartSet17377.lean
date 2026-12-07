import Form17377x81
namespace Cofactor17377
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2170640825) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17377^2) : False := by
  apply PowerfulCofactorCharts.exclude 17377 2170640825 132 [(-4255,16848)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor17377Form81.verified
end Cofactor17377
