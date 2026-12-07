import Form12049x32
namespace Cofactor12049
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2770791403) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12049^2) : False := by
  apply PowerfulCofactorCharts.exclude 12049 2770791403 110 [(-10001,6720)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor12049Form32.verified
end Cofactor12049
