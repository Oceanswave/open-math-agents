import Form3041x4
namespace Cofactor3041
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6937881658) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3041^2) : False := by
  apply PowerfulCofactorCharts.exclude 3041 6937881658 56 [(-3009,440)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3041Form4.verified
end Cofactor3041
