import PackedPhaseBytes
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan

def seedCode:ℕ:=2380225040660595744
private theorem seed_columns: binaryColumns 64 seedCode 1 1=(6174491405,2183012371) := by decide +kernel

def quickFits (k r e:ℕ):Bool:=
  let c:=(r-e)/2
  let inv:=invByte (r%256)
  let p:=if (c+seedCode*r)%2^64=0 then
    phaseBytes r inv k ((c+seedCode*r)/2^64) 6174491405 2183012371
    else phaseBytes r inv (k+8) c 1 1
  decide (49*p.2^2+400*p.1*p.2 < 50+504*2^(8*k+64+1))

theorem quick_fits_correct (k r e:ℕ) (odd:Odd r) :
    quickFits k r e=phaseFits (8*k+64) r e:=by
  let c:=(r-e)/2
  have bound:seedCode<2^64:=by decide
  unfold quickFits phaseFits
  change decide (_ < _) = decide (_ < _)
  by_cases h:(c+seedCode*r)%2^64=0
  · rw [if_pos h,phase_prefix odd (8*k) 64 seedCode c 1 1 bound (Nat.dvd_of_mod_eq_zero h),seed_columns,phase_bytes_exact odd]
  · rw [if_neg h,show 8*k+64=8*(k+8) by omega,phase_bytes_exact odd]
def quickCandidate (cap m j:ℕ):Bool :=
  let r:=2147483647*j-31*m
  let e:=68719476769*m-69273665*j
  let sq:=r*r
  let P:=2^sq.log2
  r≤cap && r%2==1 && 121*P<100*sq && 50*sq<63*P &&
    49*P≤400*r*e && 8*r*e<P && e.gcd r==1 &&
    quickFits 8 r e && quickFits 36 r e


theorem quick_candidate_eq (cap m j:ℕ):quickCandidate cap m j=candidate cap m j:=by
  let r:=2147483647*j-31*m
  by_cases eq:r%2=1
  · have O:Odd r:=⟨r/2,by omega⟩
    dsimp only [quickCandidate,candidate]
    rw [quick_fits_correct 8 r _ O,quick_fits_correct 36 r _ O]
  · unfold quickCandidate candidate
    have z:(2147483647*j-31*m)%2=0:=by change r%2=0;omega
    simp [z]

def quickSegment (m a len:ℕ):Bool:=
  !massPossible m a (a+len-1) || (List.range len).all (fun t=> !(quickCandidate sieveCap m (a+t)))
def segAt (m j:ℕ):Bool:=
  let a:=loIndex m
  let w:=hiIndex m+1-a
  quickSegment m (a+64*j) (min 64 (w-64*j))
def segCount (m:ℕ):ℕ:=(hiIndex m+1-loIndex m+63)/64
def sectionPass (m base len:ℕ):Bool:=(List.range len).all (fun j=>segAt m (base+j))
theorem section_at {m a k:ℕ} (ok:sectionPass m a k=true) {j:ℕ} (L:a≤j) (R:j<a+k) :
    segAt m j=true:=by
  have H:=List.all_eq_true.mp ok (j-a) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le L] at H

theorem slice_of_segments (m:ℕ) (H:∀j:ℕ,j<segCount m → segAt m j=true):slicePass sieveCap m=true:=by
  apply pruned_sound
  unfold prunedSlice
  apply Bool.or_eq_true_iff.mpr
  right;apply List.all_eq_true.mpr
  intro j hj
  simpa only [segAt,quickSegment,quick_candidate_eq,prunedSegment] using H j (List.mem_range.mp hj)

def quickSlice (m:ℕ):Bool:=!massPossible m (loIndex m) (hiIndex m) || sectionPass m 0 (segCount m)
theorem quick_slice_sound {m:ℕ} (H:quickSlice m=true):slicePass sieveCap m=true:=by
  apply pruned_sound
  simpa only [quickSlice,sectionPass,segAt,quickSegment,quick_candidate_eq,prunedSegment,
    segCount,prunedSlice,Nat.zero_add] using H
#print axioms quick_candidate_eq
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
