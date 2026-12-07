import Form8737x41
namespace Cofactor8737
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3432914159) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8737^2) : False := by
  apply PowerfulCofactorCharts.exclude 8737 3432914159 94 [(-5375,6888)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor8737Form41.verified
end Cofactor8737
