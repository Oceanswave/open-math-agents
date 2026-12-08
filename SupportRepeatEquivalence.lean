import UpperSupportTails
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
open OMA.S_oeis_a048820 Set

theorem supported_thick_tail {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {z L : ℝ}
    (zp : 0 < z) (lp : 0 < L) (line : Supports (ordinate f) z L) (nd : Nondyadic (ordinate f z)) :
    thickTail (bit (ordinate f z)) := by
  let s:=bit (ordinate f z)
  have all_:=supported_avoids_all hf zp lp line nd
  have words:contactWords s:=by
    refine ⟨0,fun m _=>?_⟩
    exact ⟨exclude_short (h:=3) excluded0 (all_ m),exclude_short (h:=4) excluded1 (all_ m),
      exclude_short (h:=8) excluded2 (all_ m),exclude_short (h:=4) excluded3 (all_ m)⟩
  have rec_:=nondyadic_recurrent (supported_ordinate_bounds hf zp.le nd).1 nd
  exact dense_tail (oriented_spacing words rec_) rec_

theorem nondyadic_from_bits {y : ℝ} (yp : 0 ≤ y) (mix : ∀ n,Mixed (bit y) n (n+8)) : Nondyadic y := by
  intro n j eq
  let m:=n+8
  have zero (u : ℕ) : address y (n+u)=2^u*j := by
    unfold address;rw [eq,pow_add]
    have e:(2:ℝ)^n*2^u*((j:ℝ)/2^n)=((2^u*j:ℕ):ℝ):=by push_cast;field_simp
    rw [e,Nat.floor_natCast]
  obtain ⟨i,lo,hi,one⟩:=mix n true
  have e:i=n+(i-n):=by omega
  have ord:=address_succ yp i
  rw [one] at ord
  have before:address y i=2^(i-n)*j:=by nth_rw 1 [e];exact zero _
  have after:address y (i+1)=2^((i-n)+1)*j:=by
    rw [show i+1=n+((i-n)+1) by omega];exact zero _
  rw [before,after,pow_succ] at ord
  simp only [if_true] at ord
  nlinarith only [ord]

def supportedRepeats (f : ℝ → ℝ) : Prop := ∀ z L : ℝ,0 < z → 0 < L →
    Supports (ordinate f) z L → Nondyadic (ordinate f z) →
    ∀ C : ℕ,∃ N,repeatWithin (bit (ordinate f z)) C N

theorem finite_iff_supported {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) :
    finiteRepeatTest ↔ supportedRepeats f := by
  constructor
  · intro test z L zp lp line nd C
    have clear_:=supported_avoids_all hf zp lp line nd
    obtain ⟨a,b,t,lt,large,eq⟩:=excessive_of_test test
      ⟨0,fun m _=>clear_ m⟩ (supported_thick_tail hf zp lp line nd) C
    exact ⟨b+t,a,b,t,lt,le_rfl,large,eq⟩
  · intro repeat_
    apply survives_forever_iff.mpr
    intro s live C
    obtain ⟨z,L,zp,lp,line,dig⟩:=realizes_support hf live
    have dom:=rayUnit_mem zp.le
    have l:=MinkowskiLocalSlopes.Mesh.Orbit.increasing hf (show (0:ℝ)∈Icc 0 1 by simp) (show rayUnit z∈Icc (0:ℝ) 1 from ⟨dom.1,dom.2.le⟩) dom.1
    rw [hf.2.1] at l
    have nd:=nondyadic_from_bits (y:=ordinate f z) l (fun n=>dig.symm ▸ (live (n+8)).2 n le_rfl)
    simpa only [dig] using repeat_ z L zp lp line nd C

#print axioms supported_thick_tail
#print axioms finite_iff_supported
end MinkowskiSeparation.MixedGrowth.Chords.Rotation

