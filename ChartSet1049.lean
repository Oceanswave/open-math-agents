import Form1049x5
namespace Cofactor1049
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 14105468290) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1049^2) : False := by
  apply PowerfulCofactorCharts.exclude 1049 14105468290 33 [(-999,320)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1049Form5.verified
end Cofactor1049
