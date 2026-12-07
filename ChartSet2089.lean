import Form2089x8
namespace Cofactor2089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8911391856) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2089^2) : False := by
  apply PowerfulCofactorCharts.exclude 2089 8911391856 46 [(-1961,720)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2089Form8.verified
end Cofactor2089
