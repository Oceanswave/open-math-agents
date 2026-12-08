import SmallTracePeriods
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords.Swap MinkowskiLocalSlopes.Mesh
open MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open OMA.S_oeis_a048820 Set
open scoped NNReal
noncomputable section

theorem periodic_contact_orientation {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (un:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun y=>f y-y) x):
    ∃ N:ℕ,∀ n≥N,∀ (v ctx:List Bool),let d:=v.length
      let m:=n+(2+d)
      let b:=bit x n
      let W:=(matrixWord v).merge (swapWord (!b))
      let C:=matrixWord ctx
      v.reverse=v → ctx.length ≤ n →
      (C=cubeW W ∨ C=squareW W) →
      bit x (n+1)=!b → bit x m=!b → bit x (m+1)=b →
      digitsMatrix (bit x) (n+2) d=matrixWord v →
      digitsMatrix (bit x) (n-ctx.length) ctx.length=matrixWord ctx.reverse →
      digitsMatrix (bit x) (m+2) ctx.length=C →
      if b then (trN W)^2≤2^(2+d)+1 else 2^(2+d)+4≤(trN W)^2:=by
  obtain ⟨N,good⟩:=contact_margin hf un fx nd peak
  refine ⟨N,?_⟩
  intro n late v ctx
  dsimp only
  intro pal enough reps first second last middle past future
  let d:=v.length
  let m:=n+(2+d)
  let b:=bit x n
  let t:=swapWord (!b)
  let W:=(matrixWord v).merge t
  let C:=matrixWord ctx
  have det:determinant W=1:=by
    have tdet:determinant t=1:=by dsimp [t,swapWord];split <;> decide
    rw [show W=(matrixWord v).merge t by rfl,determinant_merge,determinant_one,tdet,mul_one]
  have low:Floor 1 W:=pair_floor (matrix_diagonal v).1 (matrix_diagonal v).2 (!b)
  obtain ⟨z,lam,zp,lp,eig,trEq⟩:=positive_eigen W low det
  let e:V:=(1,z)
  have areaPos:0<areaN C:=by
    rcases reps with a|a
    · change C=cubeW W at a;rw [a];have h:=(cube_room low det).1;omega
    · change C=squareW W at a;rw [a,square_area]
      exact Nat.mul_pos (Nat.mul_pos low.2.1 low.2.2.1) (pow_pos ((show 0<3 by decide).trans_le (trace_three low det)) _)
  have E:behind C e:=by
    have ⟨sq,cu⟩:=repeated_eigen eig
    rcases reps with a|a
    · exact ⟨e,lam^3,zero_lt_one,pow_pos (zero_lt_one.trans lp) _,by change C=cubeW W at a;rw [a];exact cu⟩
    · exact ⟨e,lam^2,zero_lt_one,pow_pos (zero_lt_one.trans lp) _,by change C=squareW W at a;rw [a];exact sq⟩
  have p:0<C.b*C.c:=(by change 0<areaN C;omega)
  have cb:0<C.b:=by by_contra! h;rw [show C.b=0 by omega,zero_mul] at p;omega
  have cc:0<C.c:=by by_contra! h;rw [show C.c=0 by omega,mul_zero] at p;omega
  have Cf:Floor 1 C:=⟨(matrix_diagonal ctx).1,cb,cc,(matrix_diagonal ctx).2⟩
  have U:=behind_future hf un fx nd (m+2) ctx.length
  have P:=behind_past un.1 (n-ctx.length) ctx past
  rw [future] at U
  rw [Nat.sub_add_cancel enough] at P
  have hu:=behind_cone Cf (determinant_one ctx) U E
  have hl:=flip_cone (behind_cone Cf (determinant_one ctx) P E)
  have diag:(digitsMatrix (bit x) (n+2) d).a=(digitsMatrix (bit x) (n+2) d).d:=by
    rw [middle];exact pal_diagonal pal
  have rule:=good n late d first second last diag
  rw [middle] at rule
  have bounds:=rule z lam (coneWidth C) (coneWidth C) zp eig hu (by simpa [e] using hl)
  have width:coneWidth C=1+1/(areaN C:ℝ≥0):=by simp [coneWidth,areaN]
  rw [width,←pow_succ] at bounds
  have eq:lam^2+1=(trN W:ℝ≥0)*lam:=by simpa [trN] using trEq
  rcases reps with a|a
  · change C=cubeW W at a
    rw [a] at bounds
    obtain ⟨nine,wide⟩:=cube_room low det
    exact forced_orientation (tr:=trN W) (by omega) lp eq nine wide b bounds
  · change C=squareW W at a
    rw [a] at bounds
    have len:=word_trace_length v (!b)
    have fit:2+d<trN W:=by change v.length+3≤trN W at len;dsimp only [d];omega
    exact square_forces low det (by omega) fit lp eq b bounds

#print axioms forced_orientation
#print axioms periodic_contact_orientation
end
end MinkowskiSeparation.Swaps.Distortion

