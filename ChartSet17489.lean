import Form17489x92
namespace Cofactor17489
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2161363680) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17489^2) : False := by
  apply PowerfulCofactorCharts.exclude 17489 2161363680 133 [(-561,17480)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor17489Form92.verified
end Cofactor17489
