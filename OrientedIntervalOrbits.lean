import IntervalOrbitCrossing
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

theorem orbit_sides {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {z:ℝ}
    (hz:z∈Icc (0:ℝ) 1) (n:ℕ):
    (z≤f z → z≤(f^[n]) z) ∧ (f z≤z → (f^[n]) z≤z):=by
  have fm:f z∈Icc (0:ℝ) 1:=unit_iterate hf hz 1
  induction n with
  | zero=>exact ⟨fun _=>le_rfl,fun _=>le_rfl⟩
  | succ n ih=>
    rw [Function.iterate_succ_apply]
    exact ⟨fun h=>(ih.1 h).trans (ordered_iterate hf hz fm h n),
      fun h=>(ordered_iterate hf fm hz h n).trans (ih.2 h)⟩

theorem right_pair_test {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a z b:ℝ}
    (ap:0≤a) (az:a≤z) (zb:z≤b) (bu:b≤1) (dir:z<f z):
    (∃ l∈Ico a z,∃ u∈Ioc z b,f l=l ∧ f u=u) ↔
      ∀n:ℕ,(f^[n]) a≤z ∧ (f^[n]) z≤b:=by
  rw [fixed_pair_iff hf ap az zb bu dir.ne']
  have hz:z∈Icc (0:ℝ) 1:=⟨ap.trans az,zb.trans bu⟩
  constructor
  · exact fun h n=>⟨(h n).2.1,(h n).1.2⟩
  · intro h n
    have zz:=(orbit_sides hf hz n).1 dir.le
    have zr:=ordered_iterate hf hz ⟨hz.1.trans zb,bu⟩ zb n
    exact ⟨⟨az.trans zz,(h n).2⟩,(h n).1,zz.trans zr⟩

theorem left_pair_test {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a z b:ℝ}
    (ap:0≤a) (az:a≤z) (zb:z≤b) (bu:b≤1) (dir:f z<z):
    (∃ l∈Ico a z,∃ u∈Ioc z b,f l=l ∧ f u=u) ↔
      ∀n:ℕ,a≤(f^[n]) z ∧ z≤(f^[n]) b:=by
  rw [fixed_pair_iff hf ap az zb bu dir.ne]
  have hz:z∈Icc (0:ℝ) 1:=⟨ap.trans az,zb.trans bu⟩
  constructor
  · exact fun h n=>⟨(h n).1.1,(h n).2.2⟩
  · intro h n
    have zz:=(orbit_sides hf hz n).2 dir.le
    have lz:=ordered_iterate hf ⟨ap,az.trans hz.2⟩ hz az n
    exact ⟨⟨(h n).1,zz.trans zb⟩,lz.trans zz,(h n).2⟩
#print axioms orbit_sides
#print axioms right_pair_test
#print axioms left_pair_test
end MinkowskiSeparation.MixedGrowth.Chords
