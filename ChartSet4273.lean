import Form4273x32
namespace Cofactor4273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5530306981) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4273^2) : False := by
  apply PowerfulCofactorCharts.exclude 4273 5530306981 66 [(-2225,3648)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4273Form32.verified
end Cofactor4273
