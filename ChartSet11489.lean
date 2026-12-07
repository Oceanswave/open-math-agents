import Form11489x55
namespace Cofactor11489
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2860111833) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11489^2) : False := by
  apply PowerfulCofactorCharts.exclude 11489 2860111833 108 [(-5439,10120)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor11489Form55.verified
end Cofactor11489
