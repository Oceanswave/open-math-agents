import Mathlib
namespace MinkowskiSeparation.Crossing
open Set

def Stable (g:ℝ→ℝ) (a b x:ℝ):Prop:=
  x∈Ioo a b ∧ g x=0 ∧ ∃l r:ℝ,l<x ∧ x<r ∧ (∀t∈Ioo l x,0 ≤ g t) ∧ (∀t∈Ioo x r,g t ≤ 0)

theorem stable_or_split {g:ℝ→ℝ} (cont:Continuous g) {a b:ℝ} (ab:a<b)
    (positive:0<g a) (negative:g b<0):
    (∃x:ℝ,Stable g a b x) ∨ ∃u v:ℝ,a<u ∧ u<v ∧ v<b ∧ g u<0 ∧ 0<g v:=by
  classical
  by_cases split_:∃u v:ℝ,a<u ∧ u<v ∧ v<b ∧ g u<0 ∧ 0<g v
  · exact Or.inr split_
  left
  let P:=Icc a b ∩ g ⁻¹' Ioi 0
  have pa:a∈P:=⟨⟨le_rfl,ab.le⟩,positive⟩
  have non:P.Nonempty:=⟨a,pa⟩
  have bd:BddAbove P:=⟨b,fun t h=>h.1.2⟩
  let x:=sSup P
  have cl:x∈closure P:=csSup_mem_closure non bd
  have X:x∈Icc a b:=closure_minimal (fun _ h=>h.1) isClosed_Icc cl
  have lo:0 ≤ g x:=closure_minimal (t:=g ⁻¹' Ici 0) (fun t (h:t∈P)=>(show 0<g t from h.2).le) (isClosed_Ici.preimage cont) cl
  have xb:x<b:=lt_of_le_of_ne X.2 (by intro eq;rw [eq] at lo;exact (not_lt_of_ge lo) negative)
  have right:∀t∈Ioc x b,g t ≤ 0:=by
    intro t h
    by_contra! gt
    have p:t∈P:=⟨⟨X.1.trans h.1.le,h.2⟩,gt⟩
    exact (not_lt_of_ge (le_csSup bd p)) h.1
  have cx:x∈closure (Ioc x b):=by rw [closure_Ioc xb.ne];exact ⟨le_rfl,xb.le⟩
  have hi:g x ≤ 0:=closure_minimal (t:=g ⁻¹' Iic 0) (fun t h=>right t h) (isClosed_Iic.preimage cont) cx
  have ax:a<x:=lt_of_le_of_ne X.1 (by intro h;rw [←h] at hi;linarith)
  refine ⟨x,⟨ax,xb⟩,le_antisymm hi lo,a,b,ax,xb,?_,fun t h=>right t ⟨h.1,h.2.le⟩⟩
  intro t h
  by_contra! neg
  obtain ⟨v,V,tv⟩:=exists_lt_of_lt_csSup non h.2
  have vb:v<b:=lt_of_le_of_ne V.1.2 (by intro eq;have pv:0<g v:=V.2;rw [eq] at pv;linarith)
  exact split_ ⟨t,v,h.1,tv,vb,neg,V.2⟩
#print axioms stable_or_split
end MinkowskiSeparation.Crossing
