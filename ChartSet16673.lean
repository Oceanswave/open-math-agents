import Form16673x17
namespace Cofactor16673
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2231320733) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16673^2) : False := by
  apply PowerfulCofactorCharts.exclude 16673 2231320733 130 [(-16095,4352)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor16673Form17.verified
end Cofactor16673
