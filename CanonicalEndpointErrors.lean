import RunEndpointObstruction
namespace MinkowskiSeparation.Bisection.Fourfold
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820

noncomputable def endpoint (n:ℕ) (side:Bool):ℝ:=
  if side then point (16+n) (path n).j else point (16+n) ((path n).j+1)

noncomputable def displacement (f:ℝ→ℝ) (n:ℕ) (side:Bool):ℝ:=
  let x:=endpoint n side
  ((frame side (registers n)).1:ℝ)^2*|f x-x|

private theorem signed_difference {a b j m:ℝ} (bp:0<b) (mp:0 < m):
    m*b*|j/m-a/b|=|m*a-j*b|:=by
  rw [←abs_of_pos (mul_pos mp bp),←abs_mul]
  rw [show m*b*(j/m-a/b)= -(m*a-j*b) by field_simp;ring,abs_neg]

theorem error_register {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ) (side:Bool):
    (2:ℝ)^(16+n)*displacement f n side=
      ((frame side (registers n)).1:ℝ)*((frame side (registers n)).2.2.1:ℝ):=by
  let N:=16+n
  let j:=(path n).j
  obtain ⟨form,sz⟩:=shape n
  have M:(0:ℝ)<2^N:=by positivity
  have signs_:0<(frame side (registers n)).2.2.1:=(frame_pos n side).2.2.1
  have regs:registers n=encode (mesh N j):=(encode_path n).symm.trans (congrArg encode form)
  rw [regs] at signs_ ⊢
  unfold displacement
  rw [regs]
  cases side
  · let b:ℝ:=(vertex N (j+1)).2
    let a:ℝ:=(vertex N (j+1)).1
    have val:= (mesh_value hf (n:=N) (i:=j+1) (by dsimp [j,N];omega)).2
    have bp:0<b:=by dsimp only [b];exact_mod_cast positive N (j+1)
    have h:=signed_difference (a:=a) (j:=((j+1:ℕ):ℝ)) bp M
    change _*(_^2*|f (point N (j+1))-point N (j+1)|)=_
    rw [val]
    change 0<((j:ℤ)+1)*(vertex N (j+1)).2-((2^N:ℕ):ℤ)*(vertex N (j+1)).1 at signs_
    have sign:(j+1:ℝ)*b-(2:ℝ)^N*a>0:=by dsimp only [a,b];exact_mod_cast signs_
    change (2:ℝ)^N*(b^2*|((j+1:ℕ):ℝ)/2^N-a/b|)=b*_
    simp only [frame,encode,mesh,Bool.false_eq_true,if_false] at *
    push_cast at h ⊢
    change (2:ℝ)^N*(b^2*|((j:ℝ)+1)/2^N-a/b|)=b*(((j:ℝ)+1)*b-2^N*a)
    rw [abs_of_nonpos (by linarith only [sign] : 2^N*a-((j:ℝ)+1)*b≤0)] at h
    nlinarith only [congrArg (fun v=>b*v) h]
  · let b:ℝ:=(vertex N j).2
    let a:ℝ:=(vertex N j).1
    have val:=(mesh_value hf (n:=N) (i:=j) (by dsimp [j,N];omega)).2
    have bp:0<b:=by dsimp only [b];exact_mod_cast positive N j
    have h:=signed_difference (a:=a) (j:=(j:ℝ)) bp M
    change _*(_^2*|f (point N j)-point N j|)=_
    rw [val]
    change 0<((2^N:ℕ):ℤ)*(vertex N j).1-(j:ℤ)*(vertex N j).2 at signs_
    have sign:0<(2:ℝ)^N*a-(j:ℝ)*b:=by dsimp only [a,b];exact_mod_cast signs_
    change (2:ℝ)^N*(b^2*|(j:ℝ)/2^N-a/b|)=b*_
    simp only [frame,encode,mesh,if_true]
    push_cast
    change (2:ℝ)^N*(b^2*|(j:ℝ)/2^N-a/b|)=b*(2^N*a-(j:ℝ)*b)
    rw [abs_of_pos sign] at h
    nlinarith only [congrArg (fun v=>b*v) h]

#print axioms error_register
end MinkowskiSeparation.Bisection.Fourfold

