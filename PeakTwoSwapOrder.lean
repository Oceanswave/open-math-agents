import PeakSwapTransport
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords.Swap MinkowskiLocalSlopes.Mesh
open MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open OMA.S_oeis_a048820 Set
open scoped NNReal
noncomputable section

def swapWord (b:Bool):Word:=if b then B else A

theorem peak_order (s:Box) (v:Word) (u:V) (d:Bool) (sp:0<s.m):
    let S:=swapWord d
    let T:=swapWord (!d)
    let w:=S.merge v
    let f:=applyWord (v.merge T) u
    let l:=boxRow s
    orderAt s f d → orderAt (w.act s) u (!d) →
    if d then top v S T u l ≤ (w.m:ℝ≥0)*bottom v T u l
    else (w.m:ℝ≥0)*bottom v T u l ≤ top v S T u l:=by
  dsimp only
  have rp:0<4*(s.m:ℝ≥0):=by exact mul_pos (by norm_num) (by exact_mod_cast sp)
  cases d
  · have both:=(two_swaps v A B u (boxRow s) (b:=((A.merge v).m:ℝ≥0)) rp).1
    simp only [swapWord,Bool.false_eq_true,if_false,Bool.not_false,if_true,orderAt,boxrow_act]
    intro a b
    apply both a
    dsimp only [Word.act] at b
    push_cast at b
    convert b using 1 <;> ring
  · have both:=(two_swaps v B A u (boxRow s) (b:=((B.merge v).m:ℝ≥0)) rp).2
    simp only [swapWord,if_true,Bool.not_true,Bool.false_eq_true,if_false,orderAt,boxrow_act]
    intro a b
    have sym (l u:V):productPair l u B A=productPair l u A B:=mul_comm _ _
    rw [sym,sym] at both
    apply both a
    dsimp only [Word.act] at b
    push_cast at b
    convert b using 1 <;> ring

def finalTail (x:ℝ) (n d:ℕ):V:=(1,(tailAt x (n+(2+d))).toNNReal)

theorem contact_order {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (un:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun z=>f z-z) x):
    ∃ N:ℕ,∀ n≥N,∀ d:ℕ,let m:=n+(2+d)
      let b:=bit x n
      let v:=digitsMatrix (bit x) (n+2) d
      let t:=swapWord (!b)
      let u:=finalTail x n d
      let l:=boxRow (cellAt x n)
      bit x (n+1)=!b → bit x m=!b → bit x (m+1)=b →
      if b then top v (swapWord b) t u l ≤ (2:ℝ≥0)^(2+d)*bottom v t u l
      else (2:ℝ≥0)^(2+d)*bottom v t u l ≤ top v (swapWord b) t u l:=by
  obtain ⟨N,ok⟩:=homogeneous_conditions (peak_conditions hf un fx nd peak)
  refine ⟨N,?_⟩
  intro n late d
  dsimp only
  let m:=n+(2+d)
  let b:=bit x n
  let s:=cellAt x n
  let v:=digitsMatrix (bit x) (n+2) d
  let S:=swapWord b
  let T:=swapWord (!b)
  let u:=finalTail x n d
  intro first second last
  have sec:bit x (m+1)=!(bit x m):=by rw [second];simpa [b] using last
  have left:digitsMatrix (bit x) n (2+d)=S.merge v:=by
    rw [digits_join,digits_two _ _ first];rfl
  have right:digitsMatrix (bit x) (n+2) (d+2)=v.merge T:=by
    rw [digits_join,show n+2+d=m by dsimp [m];omega,digits_two _ _ sec,second];rfl
  have cell:(S.merge v).act s=cellAt x m:=by rw [←left];exact matrix_fits un.1 n (2+d)
  have scale_:(S.merge v).m=2^(2+d):=by rw [←left];exact (matrix_scale _ _ _).2
  have I:=fixed_interior hf un fx nd (m+2)
  have pos:0<tailAt x m:=(param_at_point (s:=cellAt x (m+2)) (positive _ _)
    (positive (m+2) (address x (m+2)+1)) I.2.1 I.2.2).1
  have uy:(u.2:ℝ)=tailAt x m:=Real.coe_toNNReal _ pos.le
  have ux:(u.1:ℝ)=1:=rfl
  have middle:=transport_chart hf un fx nd (n+2) (d+2)
  dsimp only at middle
  rw [right,show n+2+(d+2)=m+2 by dsimp [m];omega] at middle
  let F:=applyWord (v.merge T) u
  have fa:(F.1:ℝ)=factor (v.merge T) (tailAt x m):=by
    dsimp only [F,applyWord,factor];push_cast;rw [ux,uy,mul_one]
  have fb:(F.2:ℝ)=numer (v.merge T) (tailAt x m):=by
    dsimp only [F,applyWord,numer];push_cast;rw [ux,uy,mul_one]
  have a:0<(v.merge T).a:=by rw [←right];exact (matrix_scale _ _ _).1
  have fp:0<(F.1:ℝ):=by
    rw [fa];unfold factor
    have ap:0<((v.merge T).a:ℝ):=by exact_mod_cast a
    exact add_pos_of_pos_of_nonneg ap (mul_nonneg (Nat.cast_nonneg _) pos.le)
  have one:=ok n late F fp (by rw [fa,fb];exact middle) first
  have two:=ok m (by dsimp [m];omega) u (by rw [ux];norm_num) (by rw [ux,uy,one_mul]) sec
  rw [second,←cell] at two
  have cmp:=peak_order s v u b (Nat.two_pow_pos n) one two
  change (if b then top v S T u (boxRow s) ≤ ((S.merge v).m:ℝ≥0)*bottom v T u (boxRow s)
     else ((S.merge v).m:ℝ≥0)*bottom v T u (boxRow s) ≤ top v S T u (boxRow s)) at cmp
  rw [scale_,Nat.cast_pow,Nat.cast_ofNat] at cmp
  exact cmp

#print axioms peak_order
#print axioms contact_order
end
end MinkowskiSeparation.Swaps.Distortion

