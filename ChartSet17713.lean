import Form17713x17
namespace Cofactor17713
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2143103206) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17713^2) : False := by
  apply PowerfulCofactorCharts.exclude 17713 2143103206 134 [(-17135,4488)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor17713Form17.verified
end Cofactor17713
