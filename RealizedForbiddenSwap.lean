import MatchedForbiddenContexts
import InteriorPeakData
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open MinkowskiSeparation.Swaps.Distortion MinkowskiSeparation.Jump Christoffel Swap Set OMA.S_oeis_a048820
noncomputable section

theorem actual_forbidden_swap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (c:InteriorPeak f x):
    ∃N:ℕ,∀(T t h:ℕ) {α:ℝ} (v:FareyBracket α),Irrational α →
      let s:=fun i=>bit x (T+i)
      let L:=v.m+v.n
      let V:=FareyBracket.segment s (t+1) (L-2)
      let C:=matrixWord (V.take h)
      let W:=(matrixWord V).merge (swapWord (s t))
      shortCounts α (zeroPrefix s) L → ¬mechanicalPrefix α (subcounts (zeroPrefix s) t) L →
      h+1 < v.contextSpan → h+1≤t → N≤T+t-1 → 0<C.b → 0<C.c →
      traceTest (C.b*C.c) (W.a+W.d) L (!(s t))=false:=by
  obtain ⟨N,ban⟩:=forbidden_matched_word hf c.unit c.fixed c.nd c.peak
  refine ⟨N,?_⟩
  intro T t h α v irr s L V C W legal bad fit late start cb cc
  let n:=T+t-1
  let d:=L-2
  let m:=n+(2+d)
  have two:2≤L:=by dsimp [L];have:=v.mp;have:=v.np;omega
  obtain ⟨len,past,future⟩:=v.matching_exteriors irr legal bad fit late
  change (List.take h V).length=h at len
  have size:V.length=d:=FareyBracket.segment_size _ _ _
  have pal:V.reverse=V:=FareyBracket.central_palindrome legal bad
  obtain ⟨_,left_,right_,last⟩:=v.forbidden_boundary_digits irr legal bad (by omega : 1 < v.contextSpan) (by omega)
  have first:bit x n=!(s t):=by
    change bit x (T+(t-1))=!(s t) at left_
    exact (show n=T+(t-1) by dsimp [n];omega) ▸ left_
  have next_:bit x (n+1)=s t:=by dsimp [s];congr 1;dsimp [n];omega
  have tail_:bit x m=s t:=by
    change bit x (T+(t+(L-1)))=s t at last
    exact (show m=T+(t+(L-1)) by dsimp [m,n,d];omega) ▸ last
  have after_:bit x (m+1)=!(s t):=by
    change bit x (T+(t+L))=!(s t) at right_
    exact (show m+1=T+(t+L) by dsimp [m,n,d];omega) ▸ right_
  have middle:digitsMatrix (bit x) (n+2) d=matrixWord V:=by
    have hit:=reads_matrix (FareyBracket.segment_reads s (t+1) d)
    change digitsMatrix s (t+1) V.length=matrixWord V at hit
    rw [size,digits_shift] at hit
    rwa [show n+2=T+(t+1) by dsimp [n];omega]
  have leftmat:digitsMatrix (bit x) (n-h) h=matrixWord (V.take h).reverse:=by
    have eq:=reads_matrix past
    change digitsMatrix s (t-1-h) (V.take h).reverse.length=matrixWord (V.take h).reverse at eq
    rw [List.length_reverse,len,digits_shift] at eq
    rwa [show n-h=T+(t-1-h) by dsimp [n];omega]
  have rightmat:digitsMatrix (bit x) (m+2) h=C:=by
    have eq:=reads_matrix future
    change digitsMatrix s (t+L+1) (V.take h).length=C at eq
    rw [len,digits_shift] at eq
    rwa [show m+2=T+(t+L+1) by dsimp [m,n,d];omega]
  have test:=ban n start (V.take h) (V.drop h)
  dsimp only at test
  rw [List.take_append_drop,size,len,first,Bool.not_not] at test
  have fit_:h≤n:=by dsimp [n];omega
  have out:=test fit_ pal cb cc next_ tail_ after_ middle leftmat rightmat
  change traceTest (C.b*C.c) (W.a+W.d) (2+d) (!(s t))=false at out
  rwa [show 2+d=L by dsimp [d];omega] at out

#print axioms actual_forbidden_swap
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

