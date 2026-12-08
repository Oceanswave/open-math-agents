import ReturnLabelSecants
import ContactSixDigits
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

structure InteriorPeak (f:ℝ→ℝ) (x:ℝ):Prop where
  dom:x∈Ioo (0:ℝ) 1
  fixed:f x=x
  nd:Nondyadic x
  peak:IsLocalMax (fun t=>f t-t) x

theorem InteriorPeak.unit {f:ℝ→ℝ} {x:ℝ} (h:InteriorPeak f x):x∈Ico (0:ℝ) 1:=⟨h.dom.1.le,h.dom.2⟩

theorem lower_peak {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (peak:IsLocalMax (fun t=>f t-t) x):InteriorPeak f x:=
  ⟨⟨half.1,by linarith [half.2]⟩,fx,fun n j=>Orbit.no_left_dyadic hf half fx n j,peak⟩

theorem InteriorPeak.six {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (h:InteriorPeak f x):
    ∃T:ℕ,∀m≥T,Mixed (bit x) m (m+6):=by
  have rec_:=nondyadic_recurrent h.dom.1.le h.nd
  exact six_window (oriented_spacing (max_forbidden hf h.unit h.fixed h.nd h.peak) rec_) rec_

theorem InteriorPeak.bad {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (h:InteriorPeak f x):BadlyApproximable x:=by
  have rec_:=nondyadic_recurrent h.dom.1.le h.nd
  obtain ⟨B,mix⟩:=spacing_mix (oriented_spacing (max_forbidden hf h.unit h.fixed h.nd h.peak) rec_) rec_
  exact graph_bad_of_mix hf h.dom (by rw [h.fixed];exact h.unit) (by rw [h.fixed];exact h.nd) (by simpa only [h.fixed] using mix)

theorem InteriorPeak.return_cutoff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (h:InteriorPeak f x):
    ∃C:ℕ,∀(T:ℕ) (α:ℝ) (v:FareyBracket α),Irrational α →
      shortCounts α (zeroPrefix (fun j=>bit x (T+j))) (v.m+v.n) →
      ∃H:ℕ→ℤ,Walk (v.a+v.b) (v.m+v.n:ℕ) H ∧
      (∀b t:ℕ,t < v.m+v.n → profile (v.a+v.b) (v.m+v.n:ℕ) (H b) t=subcounts (zeroPrefix (fun j=>bit x (T+j))) b t) ∧
      ∀b q N:ℕ,0 < q → q < v.m+v.n → (∀i≤N,H (b+i*q)=H b) → (N+1)*q < T+b+2*q+C:=by
  obtain ⟨C,lim⟩:=shifted_return_cutoff h.unit.1 (h.bad hf)
  refine ⟨C,fun T α v irr legal=>?_⟩
  obtain ⟨H,walk,read_⟩:=legal_walk v irr legal
  exact ⟨H,walk,read_,lim T H _ _ read_⟩

theorem reflected_peak {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (valley:IsLocalMin (fun t=>f t-t) x):InteriorPeak f (1-x):=by
  have nd:Nondyadic x:=fun n j=>Orbit.no_left_dyadic hf half fx n j
  have seed:=OMA.half_localization f hf x half fx
  have wide:x∈Icc (1/4:ℝ) (3/4):=⟨by linarith [seed.1],by linarith [half.2]⟩
  have unit:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  exact ⟨⟨by linarith [half.2],by linarith [half.1]⟩,by rw [hf.2.2.2.1 x unit,fx],
    nondyadic_reflect half.1.le nd,reflected_maximum hf wide fx valley⟩

#print axioms InteriorPeak.bad
#print axioms reflected_peak
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

