import Form1681x9
namespace Cofactor1681
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 10300524959) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1681^2) : False := by
  apply PowerfulCofactorCharts.exclude 1681 10300524959 42 [(-1519,720)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1681Form9.verified
end Cofactor1681
