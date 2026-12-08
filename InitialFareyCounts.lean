import InitialFactorTable
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

theorem maximum_initial_forbidden_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (c:InteriorPeak f x):
    ∃B:ℕ,∀p≥B,∀v∈initialForbidden,block (bit x) p v.1≠v.2:=by
  obtain ⟨T,short⟩:=max_forbidden hf c.unit c.fixed c.nd c.peak
  obtain ⟨M,motif⟩:=maximum_motifs hf c.unit c.fixed c.nd c.peak
  obtain ⟨N,mixed⟩:=c.six hf
  refine ⟨max T (max M N),?_⟩
  intro p late v mem
  obtain ⟨p1,p2,p3,p4⟩:=short p (by omega)
  obtain ⟨b1,b2⟩:=mixed_six_blocks (mixed p (by omega))
  simp only [initialForbidden,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact motif _ (by omega) _ (by decide)
  · exact motif _ (by omega) _ (by decide)
  · exact motif _ (by omega) _ (by decide)
  · exact b1
  · exact b2

theorem maximum_initial_forbidden {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (peak:IsLocalMax (fun y=>f y-y) x):
    ∃B:ℕ,∀p≥B,∀v∈initialForbidden,block (bit x) p v.1≠v.2:=
  maximum_initial_forbidden_interior hf (lower_peak hf half fx peak)

def firstBracket (α:ℝ) (lo:1/6 < α) (hi:α < 1/5):FareyBracket α where
  a:=1
  m:=5
  b:=1
  n:=6
  mp:=by decide
  np:=by decide
  det:=by decide
  up:=by norm_num;linarith
  up_lt:=by norm_num;linarith
  down:=by norm_num;linarith
  down_lt:=by norm_num;linarith

theorem initial_farey_counts_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (c:InteriorPeak f x):
    ∃T:ℕ,∀α:ℝ,Irrational α → 1/6 < α → α < 1/5 →
    shortCounts α (zeroPrefix (fun j=>bit x (T+j))) 11:=by
  obtain ⟨B,all_⟩:=maximum_initial_forbidden_interior hf c
  refine ⟨B+6,?_⟩
  intro α irr lo hi
  let v:=firstBracket α lo hi
  apply extend_short_counts v irr (S:=6) (by change 5≤6;decide) (by change 6≤6;decide)
  intro p h hp lim
  let j:=B+p
  let w:Fin 4096:=⟨block (bit x) j 12,block_lt ..⟩
  have pass:initialPass w.val=true:=by
    apply List.all_eq_true.mpr
    intro kw mem
    apply List.all_eq_true.mpr
    intro i range
    have len:kw.1≤12:=by
      change kw∈initialForbidden at mem
      simp only [initialForbidden,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have inside:i+kw.1≤12:=by have:=List.mem_range.mp range;omega
    have pos:j+i≥B:=by dsimp[j];omega
    change (part (block (bit x) j 12) 12 i kw.1 != kw.2)=true
    rw [block_part _ _ _ _ _ inside,bne_iff_ne]
    exact all_ _ pos _ mem
  obtain ⟨five,sixLo,sixHi⟩:=initial_table w pass
  have num (d:ℕ) (e:d≤6):
      (zeros d (part w.val 12 6 d):ℤ)=subcounts (zeroPrefix (fun j=>bit x (B+6+j))) p d:=by
    change (zeros d (part (block (bit x) j 12) 12 6 d):ℤ)=_
    rw [block_part _ _ _ _ _ (by omega),zeros_block,shifted_zero_counts]
    congr 1;dsimp[j];omega
  by_cases small:h<6
  · have fit:0 < (h:ℝ):=by exact_mod_cast hp
    have five':(h:ℝ)≤5:=by exact_mod_cast (show h≤5 by omega)
    have pos:0 < (h:ℝ)*α:=mul_pos fit (by linarith)
    have cap:(h:ℝ)*α<1:=by nlinarith only [mul_le_mul_of_nonneg_right five' (show 0≤α by linarith),hi]
    rw [Int.floor_eq_zero_iff.mpr ⟨pos.le,cap⟩,show ⌈(h:ℝ)*α⌉=1 from Int.ceil_eq_iff.mpr ⟨by norm_num;linarith,by norm_num;linarith⟩,←num h (by omega)]
    exact ⟨by positivity,by exact_mod_cast five ⟨h,small⟩⟩
  · have hh:h=6:=by omega
    subst h
    have floor:⌊(6:ℝ)*α⌋=1:=Int.floor_eq_iff.mpr ⟨by norm_num;linarith,by norm_num;linarith⟩
    have ceil:⌈(6:ℝ)*α⌉=2:=Int.ceil_eq_iff.mpr ⟨by norm_num;linarith,by norm_num;linarith⟩
    norm_num only [Nat.cast_ofNat] at *
    rw [floor,ceil,←num 6 le_rfl]
    exact ⟨by exact_mod_cast sixLo,by exact_mod_cast sixHi⟩

theorem initial_farey_counts {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (peak:IsLocalMax (fun y=>f y-y) x):
    ∃T:ℕ,∀α:ℝ,Irrational α → 1/6 < α → α < 1/5 →
    shortCounts α (zeroPrefix (fun j=>bit x (T+j))) 11:=
  initial_farey_counts_interior hf (lower_peak hf half fx peak)

#print axioms initial_farey_counts
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

