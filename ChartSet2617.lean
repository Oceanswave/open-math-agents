import Form2617x4
namespace Cofactor2617
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7668351634) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2617^2) : False := by
  apply PowerfulCofactorCharts.exclude 2617 7668351634 52 [(-2585,408)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2617Form4.verified
end Cofactor2617
