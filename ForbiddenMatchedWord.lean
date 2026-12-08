import MatchedExteriorDirections
import CertifiedSwapExamples
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords.Swap MinkowskiLocalSlopes.Mesh
open MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open OMA.S_oeis_a048820 Set
open scoped NNReal
noncomputable section

theorem matrix_diagonal (v:List Bool):0<(matrixWord v).a ∧ 0<(matrixWord v).d:=by
  induction v with
  | nil=>decide
  | cons b v ih=>cases b <;> simp [matrixWord,rbit,lbit,Word.merge] <;> omega

theorem forbidden_matched_word {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (un:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun y=>f y-y) x):
    ∃ N:ℕ,∀ n≥N,∀ ctx rest:List Bool,let v:=ctx++rest
      let d:=v.length
      let m:=n+(2+d)
      let b:=bit x n
      let C:=matrixWord ctx
      let W:=(matrixWord v).merge (swapWord (!b))
      ctx.length ≤ n → v.reverse=v → 0<C.b → 0<C.c →
      bit x (n+1)=!b → bit x m=!b → bit x (m+1)=b →
      digitsMatrix (bit x) (n+2) d=matrixWord v →
      digitsMatrix (bit x) (n-ctx.length) ctx.length=matrixWord ctx.reverse →
      digitsMatrix (bit x) (m+2) ctx.length=C →
      traceTest (C.b*C.c) (W.a+W.d) (2+d) b=false:=by
  obtain ⟨N,good⟩:=contact_trace_test hf un fx nd peak
  refine ⟨N,?_⟩
  intro n late ctx rest
  dsimp only
  intro enough pal cb cc first second last middle past future
  let v:=ctx++rest
  let d:=v.length
  let m:=n+(2+d)
  let b:=bit x n
  let t:=swapWord (!b)
  let C:=matrixWord ctx
  let W:=(matrixWord v).merge t
  let u:=finalTail x n d
  let l:=boxRow (cellAt x n)
  have dia:(digitsMatrix (bit x) (n+2) d).a=(digitsMatrix (bit x) (n+2) d).d:=by
    rw [middle];exact pal_diagonal pal
  obtain ⟨z,lam,zp,lp,ee,ok⟩:=good n late d first second last dia
  rw [middle] at ee ok
  let e:V:=(1,z)
  have det:determinant C=1:=determinant_one _
  obtain ⟨ca,cd⟩:=matrix_diagonal ctx
  have low:Floor 1 C:=⟨ca,cb,cc,cd⟩
  have ta:0<t.a:=by dsimp [t,swapWord];split <;> decide
  have overall:W=C.merge ((matrixWord rest).merge t):=by
    dsimp [W,v,C];rw [append_matrix,assoc_word]
  have E:behind C e:=behind_eigen overall (merge_positive (matrix_diagonal rest).1 ta)
    (show 0<e.1 from zero_lt_one) (zero_lt_one.trans lp) ee
  have U:behind C u:=by
    have h:=behind_future hf un fx nd (m+2) ctx.length
    rw [future] at h;exact h
  have P:behind C l.swap:=by
    have h:=behind_past un.1 (n-ctx.length) ctx past
    rw [Nat.sub_add_cancel enough] at h
    exact h
  have fcone:=behind_cone low det U E
  have pcone:=flip_cone (behind_cone low det P E)
  have width:coneWidth C=1+1/((C.b*C.c:ℕ):ℝ≥0):=by simp [coneWidth]
  rw [width] at fcone pcone
  exact ok (C.b*C.c) (Nat.mul_pos cb cc) fcone (by simpa [e] using pcone)

#print axioms forbidden_matched_word
end
end MinkowskiSeparation.Swaps.Distortion

