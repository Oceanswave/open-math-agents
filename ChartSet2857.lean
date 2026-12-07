import Form2857x16
namespace Cofactor2857
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7232653744) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2857^2) : False := by
  apply PowerfulCofactorCharts.exclude 2857 7232653744 54 [(-2345,1632)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2857Form16.verified
end Cofactor2857
