import ProjectiveCells
open private CapturedTuple.minkRange from CapturedTuple
namespace MinkowskiProjective
open Set MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820

def Occupied (f : ℝ→ℝ) (n j w i : ℕ) := ∃ x∈Icc (0:ℝ) 1, f x=x ∧
    (2^w*j+i:ℕ) < (2:ℝ)^(n+w)*x ∧ (2:ℝ)^(n+w)*x < ((2^w*j+i:ℕ):ℝ)+1

private theorem index_eq {i k : ℕ} {t : ℝ} (l : (i:ℝ)<t) (u : t< (i:ℝ)+1)
    (lo : (k:ℝ)≤t) (hi : t≤k+1) : k=i:=by
  have l' : (i:ℝ)<(k:ℝ)+1:=l.trans_le hi
  have u' : (k:ℝ)<(i:ℝ)+1:=lo.trans_lt u
  have a : i<k+1:=by exact_mod_cast l'
  have b : k < i+1:=by exact_mod_cast u'
  omega

theorem common_transform {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) (n j w : ℕ) :
    ∃ A B C D : ℝ,∀ i<2^w,Occupied f n j w i →
      ∃ u y : ℝ, point w i≤u ∧ u≤point w (i+1) ∧ (i:ℝ)/2^w≤y ∧ y≤(i+1:ℝ)/2^w ∧
        0<C+D*u ∧ Lies A B C D u y := by
  let a : ℝ:=(vertex n j).1
  let b : ℝ:=(vertex n j).2
  let c : ℝ:=(vertex n (j+1)).1
  let d : ℝ:=(vertex n (j+1)).2
  refine ⟨2^n*a-j*b,2^n*(c-a)-j*(d-b),b,d-b,?_⟩
  intro i fit mem
  obtain ⟨x,hx,fx,lo,hi⟩:=mem
  have pow : (2:ℝ)^(n+w)*x=2^w*(2^n*x):=by rw [pow_add];ring
  rw [pow] at lo hi
  push_cast at lo hi
  have step : (0:ℝ)<2^w:=by positivity
  have icap : (i:ℝ)+1≤(2:ℝ)^w:=by exact_mod_cast fit
  have l : (j:ℝ) < (2:ℝ)^n*x:=by
    apply (mul_lt_mul_iff_right₀ step).mp
    nlinarith only [lo,Nat.cast_nonneg (α:=ℝ) i]
  have r : (2:ℝ)^n*x<j+1:=by
    apply (mul_lt_mul_iff_right₀ step).mp
    nlinarith only [hi,icap]
  obtain ⟨k,_,enc⟩:=MinkowskiLocalSlopes.Mesh.cover hf hx n
  obtain ⟨_,_,_,_,_,u,hu,bary,ord⟩:=enc
  change (2:ℝ)^n*f x=k+f u at ord
  rw [fx] at ord
  have ur:=CapturedTuple.minkRange hf u hu
  have kEq : k=j:=index_eq l r (by linarith [ur.1]) (by linarith [ur.2])
  subst k
  change (1-u)*(a-x*b)+u*(c-x*d)=0 at bary
  have yl : (i:ℝ) < (2:ℝ)^w*f u:=by
    rw [ord,mul_add] at lo
    linarith only [lo]
  have yr : (2:ℝ)^w*f u< (i:ℝ)+1:=by
    rw [ord,mul_add] at hi
    linarith only [hi]
  obtain ⟨k,_,ul,uu,fl,fu⟩:=locate hf hu w
  obtain rfl:=index_eq yl yr fl fu
  have bp : 0<b:=by dsimp [b];exact_mod_cast positive n j
  have dp : 0<d:=by dsimp [d];exact_mod_cast positive n (j+1)
  have den : 0<b+(d-b)*u:=by
    rcases lt_or_ge u 1 with lt|ge
    · nlinarith only [mul_pos (sub_pos.mpr lt) bp,mul_nonneg hu.1 dp.le]
    · rw [le_antisymm hu.2 ge];linarith
  refine ⟨u,f u,ul,uu,(div_le_iff₀ step).mpr (by linarith only [yl,mul_comm (f u) ((2:ℝ)^w)]),
    (le_div_iff₀ step).mpr (by linarith only [yr,mul_comm (f u) ((2:ℝ)^w)]),den,?_⟩
  unfold Lies
  linear_combination -(b+(d-b)*u)*ord-(2:ℝ)^n*bary
#print axioms common_transform
end MinkowskiProjective

