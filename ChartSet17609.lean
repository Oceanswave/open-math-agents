import Form17609x35
namespace Cofactor17609
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2151533134) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17609^2) : False := by
  apply PowerfulCofactorCharts.exclude 17609 2151533134 133 [(-15159,8960)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor17609Form35.verified
end Cofactor17609
