import FixedSetPacking
import CrossingCensus
open private TwoLowerContacts.middle from NativeTwoContacts
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set

theorem reversal_fixed_ordinate {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (h:reversedEdge n i):
    ∃ x∈Ioo (5/12:ℝ) (3/7),f x=x ∧ x∈Icc ((i:ℝ)/2^n) (((i:ℝ)+1)/2^n):=by
  have fit:=h.1
  have w:= (vertex_comparison hf n i (i+1) fit.le fit).mp h.2
  have order:=strict_point_order (show i < i+1 by omega) fit
  obtain ⟨x,wx,fx⟩:=TwoLowerContacts.middle hf (by linarith only [w.1]) (by linarith only [w.2.1]) order (Or.inr w.2.2)
  have u:x∈Icc (0:ℝ) 1:=⟨by linarith only [w.1,wx.1],by linarith only [wx.2,w.2.1]⟩
  have L:=Orbit.increasing hf (mesh_value hf fit.le).1 u wx.1.le
  have R:=Orbit.increasing hf u (mesh_value hf fit).1 wx.2.le
  rw [fx,(mesh_value hf fit.le).2] at L
  rw [fx,(mesh_value hf fit).2,Nat.cast_succ] at R
  exact ⟨x,⟨w.1.trans wx.1,wx.2.trans w.2.1⟩,fx,L,R⟩

theorem reversal_spacing {n i j:ℕ} (a:reversedEdge n i) (b:reversedEdge n j) (lt:i < j):i+2≤j:=by
  by_contra! close
  have eq:j=i+1:=by omega
  subst j
  exact (not_lt_of_ge a.2.2.2.2.le) b.2.2.2.1

private theorem packed_reversals {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n:ℕ} (T:Finset ℕ)
    (rev:∀ i∈T,reversedEdge n i) {a b:ℝ}
    (bound:∀ i∈T,∀ x∈Ioo (5/12:ℝ) (3/7),x∈Icc ((i:ℝ)/2^n) (((i:ℝ)+1)/2^n) → x∈Icc a b)
    (large:1 < T.card):(T.card:ℝ)≤64*((b-a)*(2:ℝ)^n)^fixedExponent:=by
  classical
  choose g seed fixed_ row using (fun i:T=>reversal_fixed_ordinate hf (rev i i.2))
  let M:ℝ:=(2:ℝ)^n
  have mp:0<M:=by dsimp[M];positivity
  have apart (i j:T) (ij:i < j):1/M≤g j-g i:=by
    have le_:=reversal_spacing (rev i i.2) (rev j j.2) ij
    have gap:(i.val:ℝ)+2≤(j.val:ℝ):=by exact_mod_cast le_
    have e:1/M≤(j.val:ℝ)/M-((i.val:ℝ)+1)/M:=by
      rw [←sub_div];apply div_le_div_of_nonneg_right _ mp.le;linarith only [gap]
    exact e.trans (sub_le_sub (row j).1 (row i).2)
  have mono:StrictMono g:=fun i j h=>sub_pos.mp ((one_div_pos.mpr mp).trans_le (apart i j h))
  let S:=Finset.univ.image g
  have card:S.card=T.card:=by rw [Finset.card_image_of_injective _ mono.injective,Finset.card_univ,Fintype.card_coe]
  have sep:∀ x∈S,∀ y∈S,x < y → 1/M≤y-x:=by
    intro x wx y wy lt
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp wx
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp wy
    exact apart i j (mono.lt_iff_lt.mp lt)
  have pts:∀ x∈S,x∈Icc (0:ℝ) 1 ∧ f x=x:=by
    intro x w;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp w
    exact ⟨⟨by linarith only [(seed i).1],by linarith only [(seed i).2]⟩,fixed_ i⟩
  have loc:∀ x∈S,x∈Icc a b:=by
    intro x w;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp w
    exact bound i i.2 _ (seed i) (row i)
  have count:=fixed_packing hf (one_div_pos.mpr mp) S pts sep loc (card ▸ large)
  rwa [card,div_div_eq_mul_div,div_one] at count

theorem reversal_row_packing (n:ℕ):((reversedEdges n).card:ℝ)≤
    max 1 (64*((2:ℝ)^n/84)^fixedExponent):=by
  by_cases small:(reversedEdges n).card≤1
  · exact (show ((reversedEdges n).card:ℝ)≤1 by exact_mod_cast small).trans (le_max_left ..)
  have hf:=MinkowskiConstruction.exists_question
  have h:=packed_reversals hf (reversedEdges n) (fun _ w=>mem_reversedEdges.mp w) (a:=5/12) (b:=3/7)
    (fun _ _ _ wx _=>⟨wx.1.le,wx.2.le⟩) (by omega)
  rw [show ((3/7:ℝ)-5/12)*(2:ℝ)^n=(2:ℝ)^n/84 by ring] at h
  exact h.trans (le_max_right ..)

theorem reversal_window_packing (n j m:ℕ) (pos:0 < m):
    (((reversedEdges n).filter (fun i=>j ≤ i ∧ i < j+m)).card:ℝ)≤64*(m:ℝ)^fixedExponent:=by
  let T:=(reversedEdges n).filter (fun i=>j ≤ i ∧ i < j+m)
  by_cases small:T.card≤1
  · have big:1≤(m:ℝ)^fixedExponent:=Real.one_le_rpow (by exact_mod_cast pos) (by norm_num [fixedExponent])
    have num:(T.card:ℝ)≤1:=by exact_mod_cast small
    change (T.card:ℝ)≤_;linarith only [num,big]
  have hf:=MinkowskiConstruction.exists_question
  have hp:0<(2:ℝ)^n:=by positivity
  have h:=packed_reversals hf T (fun _ w=>mem_reversedEdges.mp (Finset.mem_filter.mp w).1)
    (a:=(j:ℝ)/2^n) (b:=((j:ℝ)+m)/2^n) (fun i w _ _ row=>by
      obtain ⟨lo,hi⟩:=(Finset.mem_filter.mp w).2
      exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast lo) hp.le).trans row.1,
        row.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hi) hp.le)⟩) (by omega)
  rwa [show (((j:ℝ)+m)/2^n-j/2^n)*(2:ℝ)^n=m by field_simp;ring] at h

#print axioms reversal_fixed_ordinate
#print axioms reversal_spacing
#print axioms reversal_row_packing
#print axioms reversal_window_packing
end MinkowskiSeparation.MixedGrowth.Chords

