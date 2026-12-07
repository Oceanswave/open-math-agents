import Form13577x11
namespace Cofactor13577
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2558793796) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13577^2) : False := by
  apply PowerfulCofactorCharts.exclude 13577 2558793796 117 [(-13335,2552)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13577Form11.verified
end Cofactor13577
