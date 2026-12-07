import Form11681x41
namespace Cofactor11681
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2828684333) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11681^2) : False := by
  apply PowerfulCofactorCharts.exclude 11681 2828684333 109 [(-8319,8200)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor11681Form41.verified
end Cofactor11681
