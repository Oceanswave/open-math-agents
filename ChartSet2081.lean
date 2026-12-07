import Form2081x20
namespace Cofactor2081
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8934215990) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2081^2) : False := by
  apply PowerfulCofactorCharts.exclude 2081 8934215990 46 [(-1281,1640)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2081Form20.verified
end Cofactor2081
