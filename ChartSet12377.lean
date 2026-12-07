import Form12377x64
namespace Cofactor12377
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2721620539) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12377^2) : False := by
  apply PowerfulCofactorCharts.exclude 12377 2721620539 112 [(-4185,11648)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor12377Form64.verified
end Cofactor12377
