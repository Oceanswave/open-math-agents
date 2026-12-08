import OMAReductions.R_oeis_a048820_R1_H3_R18_H1_R1
/-! A rational input escapes the seed interval by an integer-coded iterate precisely when its directed cover exists. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R18_H1_R1_H1_R1
open Set OMA.S_oeis_a048820
def H1 : Prop := let Rec:=fun (C:ℕ→ℕ→ℕ×ℕ)=>∀ p q:ℕ,C p q=(if p=0 then (0,0) else if q≤p then (1,0) else if 2*p≤q then (let v:=C p (q-p); (v.1,v.2+1)) else (let v:=C (2*p-q) p; (2^v.2+v.1,v.2+1)))
  let V:=fun (C:ℕ→ℕ→ℕ×ℕ) (y:ℚ) (n:ℕ)=>let v:=((fun z:ℕ×ℕ=>C z.1 (2^z.2))^[n]) (C y.num.toNat y.den); (v.1:ℚ)/2^v.2
  ∀ C:ℕ→ℕ→ℕ×ℕ,Rec C → ∀ y∈Icc (5/12:ℚ) (3/7),∃ n:ℕ,V C y n∉Icc (5/12:ℚ) (3/7)
def H2 : Prop := let Rec:=fun (C:ℕ→ℕ→ℕ×ℕ)=>∀ p q:ℕ,C p q=(if p=0 then (0,0) else if q≤p then (1,0) else if 2*p≤q then (let v:=C p (q-p); (v.1,v.2+1)) else (let v:=C (2*p-q) p; (2^v.2+v.1,v.2+1)))
  let V:=fun (C:ℕ→ℕ→ℕ×ℕ) (y:ℚ) (n:ℕ)=>let v:=((fun z:ℕ×ℕ=>C z.1 (2^z.2))^[n]) (C y.num.toNat y.den); (v.1:ℚ)/2^v.2
  ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∃ C:ℕ→ℕ→ℕ×ℕ,Rec C ∧ ∀ y∈Icc (5/12:ℚ) (3/7),∀ n:ℕ,((V C y n:ℚ):ℝ)=(f^[n+1]) (y:ℝ)
def H3 : Prop := let D:=fun (f:ℝ→ℝ) (r:ℚ)=>if (r:ℝ)∈Set.Icc (0:ℝ) 1 then Set.Ioo (r:ℝ) (f r) ∪ Set.Ioo (f r) (r:ℝ) else ∅
  let I:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool) (v:ℕ×ℕ)=>let r:=(v.1:ℝ)/v.2;let w:=1/(v.2:ℝ)^2;if Q < v.2 ∧ v.1≤v.2 then (if dir then (if r<f r then Set.Ioo (r-w) r else ∅) else (if f r<r then Set.Ioo r (r+w) else ∅)) else ∅
  let U:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool) (v:ℚ⊕(ℕ×ℕ))=>match v with | .inl r=>D f r | .inr v=>I f Q dir v
  let T:=fun (f:ℝ→ℝ) (Q:ℕ) (dir:Bool) (l h:ℚ)=>∃ S:Finset (ℚ⊕(ℕ×ℕ)),∀ x∈Set.Icc l h,∃ v∈S,(x:ℝ)∈U f Q dir v
  let E:=fun (f:ℝ→ℝ) (r y:ℚ)=>∃ Q:ℕ,1/((Q:ℝ)+1)^2≤|(y:ℝ)-r| ∧ (if r < y then T f Q false y (3/7) else T f Q true (5/12) y)
  ∀ f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f → ∀ r y:ℚ,r∈Icc 0 1 → y∈Icc (5/12:ℚ) (3/7) → (y:ℝ)=f (r:ℝ) → r≠y → (E f r y ↔ ∃ n:ℕ,(f^[n]) (y:ℝ)∉Icc (5/12:ℝ) (3/7))
theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1_H3_R18_H1_R1.H1 := by
  intro escape exact_ tail f hf r y hr hy eq ne
  obtain ⟨C,rec_,ev⟩:=exact_ f hf
  obtain ⟨n,ex⟩:=escape C rec_ y hy
  apply (tail f hf r y hr hy eq ne).mpr
  refine ⟨n+1,?_⟩
  rw [←ev y hy n]
  intro hit
  apply ex
  have hc:((5/12:ℚ):ℝ)=(5:ℝ)/12:=by norm_num
  have hd:((3/7:ℚ):ℝ)=(3:ℝ)/7:=by norm_num
  rw [←hc,←hd] at hit
  exact ⟨Rat.cast_le.mp hit.1,Rat.cast_le.mp hit.2⟩
end OMA.R_oeis_a048820_R1_H3_R18_H1_R1_H1_R1
