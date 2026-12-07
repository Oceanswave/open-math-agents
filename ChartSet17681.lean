import Form17681x65
namespace Cofactor17681
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2145688227) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17681^2) : False := by
  apply PowerfulCofactorCharts.exclude 17681 2145688227 133 [(-9231,15080)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor17681Form65.verified
end Cofactor17681
