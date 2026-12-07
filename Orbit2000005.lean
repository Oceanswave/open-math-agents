import Cache2000000
import OrbitGrid
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
theorem escape2000005 {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {m k : ℕ} (depth : m≤2000005)
    (odd : k%2=1) (mem : (k:ℝ)/2^m∈Ioo (5/12:ℝ) (3/7)) :
    ∃ i : ℕ, 1/2^m < |(f^[i]) ((k:ℝ)/2^m)-(k:ℝ)/2^m| := by
  exact empty_interior depth odd hf
    (uniform_cell hf (MinkowskiMidpoints.Batch.Cached.reach2000000 2000000 (by decide) (le_refl _))) mem
#print axioms escape2000005
end MinkowskiLocalSlopes.Mesh.Orbit

