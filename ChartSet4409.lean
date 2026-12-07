import Form4409x40
namespace Cofactor4409
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5415988936) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4409^2) : False := by
  apply PowerfulCofactorCharts.exclude 4409 5415988936 67 [(-1209,4240)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4409Form40.verified
end Cofactor4409
