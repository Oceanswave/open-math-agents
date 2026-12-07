import Form6737x31
namespace Cofactor6737
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4082505729) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6737^2) : False := by
  apply PowerfulCofactorCharts.exclude 6737 4082505729 83 [(-4815,4712)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6737Form31.verified
end Cofactor6737
