import Form17881x59
namespace Cofactor17881
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2129658488) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17881^2) : False := by
  apply PowerfulCofactorCharts.exclude 17881 2129658488 134 [(-10919,14160)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor17881Form59.verified
end Cofactor17881
