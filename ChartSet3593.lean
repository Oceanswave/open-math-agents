import Form3593x28
namespace Cofactor3593
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6207732909) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3593^2) : False := by
  apply PowerfulCofactorCharts.exclude 3593 6207732909 60 [(-2025,2968)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3593Form28.verified
end Cofactor3593
