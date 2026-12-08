import TrappedSeedHull
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

theorem interval_fixed_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (an:0≤a) (ab:a≤b) (bu:b≤1):
    (∃ x∈Icc a b,f x=x) ↔ ∀n:ℕ,(f^[n]) a≤b ∧ a≤(f^[n]) b:=by
  have unit:Icc a b⊆Icc (0:ℝ) 1:=fun _ h=>⟨an.trans h.1,h.2.trans bu⟩
  have cont:=hf.1.mono unit
  constructor
  · rintro ⟨x,hx,fx⟩ n
    have l:=ordered_iterate hf (unit (left_mem_Icc.mpr ab)) (unit hx) hx.1 n
    have r:=ordered_iterate hf (unit hx) (unit (right_mem_Icc.mpr ab)) hx.2 n
    rw [fixed_iterate fx] at l r
    exact ⟨l.trans hx.2,hx.1.trans r⟩
  · intro stay
    by_contra! absent
    let g:=fun t:ℝ=>f t-t
    have C:ContinuousOn g (Icc a b):=cont.sub continuousOn_id
    have sign {u v:ℝ} (hu:u∈Icc a b) (hv:v∈Icc a b) (lu:g u≤0) (rv:0≤g v):False:=by
      obtain ⟨x,hx,z⟩:=isPreconnected_Icc.intermediate_value hu hv C (show (0:ℝ)∈Icc (g u) (g v) from ⟨lu,rv⟩)
      exact absent x hx (sub_eq_zero.mp z)
    by_cases pos:a≤f a
    · have right:∀t∈Icc a b,t<f t:=by
        intro t ht
        by_contra! ge
        exact sign ht (left_mem_Icc.mpr ab) (sub_nonpos.mpr ge) (sub_nonneg.mpr pos)
      obtain ⟨n,out⟩:=finite_escape_right ab cont right
      exact (not_lt_of_ge (stay n).1) out
    · have left:∀t∈Icc a b,f t<t:=by
        intro t ht
        by_contra! ge
        exact sign (left_mem_Icc.mpr ab) ht (sub_nonpos.mpr (le_of_not_ge pos)) (sub_nonneg.mpr ge)
      obtain ⟨n,out⟩:=finite_escape_left ab cont left
      exact (not_lt_of_ge (stay n).2) out

theorem fixed_pair_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a z b:ℝ}
    (ap:0≤a) (az:a≤z) (zb:z≤b) (bu:b≤1) (nz:f z≠z):
    (∃ l∈Ico a z,∃ u∈Ioc z b,f l=l ∧ f u=u) ↔
    ∀n:ℕ,(f^[n]) z∈Icc a b ∧ z∈Icc ((f^[n]) a) ((f^[n]) b):=by
  have L:=interval_fixed_iff hf ap az (zb.trans bu)
  have R:=interval_fixed_iff hf (ap.trans az) zb bu
  constructor
  · rintro ⟨l,hl,u,hu,fl,fu⟩ n
    have p:=L.mp ⟨l,⟨hl.1,hl.2.le⟩,fl⟩ n
    have q:=R.mp ⟨u,⟨hu.1.le,hu.2⟩,fu⟩ n
    exact ⟨⟨p.2,q.1⟩,p.1,q.2⟩
  · intro h
    obtain ⟨l,hl,fl⟩:=L.mpr (fun n=>⟨(h n).2.1,(h n).1.1⟩)
    obtain ⟨u,hu,fu⟩:=R.mpr (fun n=>⟨(h n).1.2,(h n).2.2⟩)
    exact ⟨l,⟨hl.1,lt_of_le_of_ne hl.2 (fun e=>nz (e ▸ fl))⟩,
      u,⟨lt_of_le_of_ne hu.1 (fun e=>nz (e ▸ fu)),hu.2⟩,fl,fu⟩

theorem nonempty_image_test {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a z b:ℝ}
    (ap:0≤a) (az:a≤z) (zb:z≤b) (bu:b≤1) (nz:f z≠z):
    (∃ l∈Ico a z,∃ u∈Ioc z b,f l=l ∧ f u=u) ↔
    ∀n:ℕ,(f^[n]) z∈Icc a b ∧ z∈(f^[n]) '' Icc a b:=by
  rw [fixed_pair_iff hf ap az zb bu nz]
  have unit:Icc a b⊆Icc (0:ℝ) 1:=fun _ h=>⟨ap.trans h.1,h.2.trans bu⟩
  have left:=left_mem_Icc.mpr (az.trans zb)
  have right:=right_mem_Icc.mpr (az.trans zb)
  have maps:MapsTo f (Icc (0:ℝ) 1) (Icc 0 1):=fun x h=>unit_iterate hf h 1
  have image (n:ℕ):z∈Icc ((f^[n]) a) ((f^[n]) b) ↔ z∈(f^[n]) '' Icc a b:=by
    constructor
    · intro hz
      exact intermediate_value_Icc (az.trans zb) ((hf.1.iterate maps n).mono unit) hz
    · rintro ⟨t,ht,rfl⟩
      exact ⟨ordered_iterate hf (unit left) (unit ht) ht.1 n,ordered_iterate hf (unit ht) (unit right) ht.2 n⟩
  simp only [←image]
#print axioms interval_fixed_iff
#print axioms fixed_pair_iff
#print axioms nonempty_image_test
end MinkowskiSeparation.MixedGrowth.Chords
