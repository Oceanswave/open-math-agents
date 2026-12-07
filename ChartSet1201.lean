import Form1201x24
namespace Cofactor1201
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 12888701417) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1201^2) : False := by
  apply PowerfulCofactorCharts.exclude 1201 12888701417 35 [(-49,1200)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1201Form24.verified
end Cofactor1201
