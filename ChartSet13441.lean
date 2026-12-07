import Form13441x65
namespace Cofactor13441
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2576025238) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13441^2) : False := by
  apply PowerfulCofactorCharts.exclude 13441 2576025238 116 [(-4991,12480)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13441Form65.verified
end Cofactor13441
