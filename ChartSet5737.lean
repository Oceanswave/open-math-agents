import Form5737x51
namespace Cofactor5737
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4544100569) (cop : x.Coprime y) (eq : x^4+y^4=b^3*5737^2) : False := by
  apply PowerfulCofactorCharts.exclude 5737 4544100569 76 [(-535,5712)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor5737Form51.verified
end Cofactor5737
