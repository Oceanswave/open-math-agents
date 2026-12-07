import Form10433x32
namespace Cofactor10433
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3049989630) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10433^2) : False := by
  apply PowerfulCofactorCharts.exclude 10433 3049989630 103 [(-8385,6208)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor10433Form32.verified
end Cofactor10433
