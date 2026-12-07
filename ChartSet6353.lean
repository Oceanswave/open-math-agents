import Form6353x32
namespace Cofactor6353
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4245399823) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6353^2) : False := by
  apply PowerfulCofactorCharts.exclude 6353 4245399823 80 [(-4305,4672)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6353Form32.verified
end Cofactor6353
