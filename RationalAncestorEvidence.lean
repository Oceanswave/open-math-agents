import RationalAncestorReduction
import NondyadicShadow
import FiniteTreeEscape
open private MinkowskiSeparation.CenterGrowth.only_vertex from FiniteTreeEscape
namespace MinkowskiSeparation.Shadow
open MinkowskiSeparation.CenterGrowth MinkowskiLocalSlopes.Mesh
theorem rational_ancestors : OMA.R_oeis_a048820_R1_H3_R12_H1_R1.H2:=by
  intro V laws n i hi meets removed
  have same:V=vertex:=funext fun n=>funext fun i=>MinkowskiSeparation.CenterGrowth.only_vertex laws n i
  subst V
  obtain ⟨wl,wr,dlo,dup⟩:=meets
  have live:Live (mesh n i):=⟨⟨wl,wr⟩,dlo,dup⟩
  obtain ⟨e,p,q,four,qp,pq,large,nd,small,ix⟩:=removed
  let k:=e*e
  have add:k+(n-k)=n:=by dsimp [k];omega
  obtain ⟨x,hx⟩:=track_of_live hi live
  have hx':Track (mesh (k+(n-k)) i) x ∧ Touch (mesh (k+(n-k)) i):=by rw [add];exact hx
  have parent:=live_of_track (track_ancestor (k:=k) (t:=n-k) hx')
  change Live (mesh (e*e) (i/2^(n-e*e))) at parent
  rw [ix] at parent
  exact nondyadic_exclusion qp pq large four nd parent
#print axioms rational_ancestors
end MinkowskiSeparation.Shadow

