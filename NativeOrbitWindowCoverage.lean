import NativeOrbitWindow
import DyadicTrappingOrbit
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh Bisection
theorem common_orbit_window : OMA.R_oeis_a048820_R1_H3_R8_H1_R1_H1_R2.H2:=by
  intro f hf
  refine ⟨forcedIndexTenMillion,fun x hx fx=>?_⟩
  obtain ⟨l,r⟩:=cell_address hx.1.le 11432464
  have eq:address x 11432464=forcedIndexTenMillion:=lower_forced_digits_ten hf hx fx
  rw [eq] at l r
  exact ⟨l,r.le⟩
#print axioms common_orbit_window
end MinkowskiSeparation.MixedGrowth
