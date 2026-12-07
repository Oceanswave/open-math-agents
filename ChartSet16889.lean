import Form16889x83
namespace Cofactor16889
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2212255128) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16889^2) : False := by
  apply PowerfulCofactorCharts.exclude 16889 2212255128 130 [(-3111,16600)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor16889Form83.verified
end Cofactor16889
