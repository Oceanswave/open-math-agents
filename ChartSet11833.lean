import Form11833x13
namespace Cofactor11833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2804408392) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11833^2) : False := by
  apply PowerfulCofactorCharts.exclude 11833 2804408392 109 [(-11495,2808)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor11833Form13.verified
end Cofactor11833
