import Form3697x36
namespace Cofactor3697
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6090760661) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3697^2) : False := by
  apply PowerfulCofactorCharts.exclude 3697 6090760661 61 [(-1105,3528)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3697Form36.verified
end Cofactor3697
