import Form3529x35
namespace Cofactor3529
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6282561214) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3529^2) : False := by
  apply PowerfulCofactorCharts.exclude 3529 6282561214 60 [(-1079,3360)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3529Form35.verified
end Cofactor3529
