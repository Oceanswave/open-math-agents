import Form10529x23
namespace Cofactor10529
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3031422134) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10529^2) : False := by
  apply PowerfulCofactorCharts.exclude 10529 3031422134 103 [(-9471,4600)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor10529Form23.verified
end Cofactor10529
