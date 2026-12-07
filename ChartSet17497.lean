import Form17497x91
namespace Cofactor17497
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2160704815) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17497^2) : False := by
  apply PowerfulCofactorCharts.exclude 17497 2160704815 133 [(-935,17472)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor17497Form91.verified
end Cofactor17497
