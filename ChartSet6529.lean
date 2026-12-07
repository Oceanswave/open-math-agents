import Form6529x48
namespace Cofactor6529
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4168758358) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6529^2) : False := by
  apply PowerfulCofactorCharts.exclude 6529 4168758358 81 [(-1921,6240)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6529Form48.verified
end Cofactor6529
