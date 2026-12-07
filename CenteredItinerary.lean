import CenteredWordBounds
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def Located (n i:ℕ) (z:ℝ) := (i:ℝ) ≤ (2:ℝ)^n*z ∧ (2:ℝ)^n*z ≤ i+1

private theorem parent_data {n t J r:ℕ} {z:ℝ}
    (h:Located (n+t) (J*2^t+r) z) :
    (J:ℝ)*(2:ℝ)^t+r ≤ ((2:ℝ)^n*z)*(2:ℝ)^t ∧
    ((2:ℝ)^n*z)*(2:ℝ)^t ≤ (J:ℝ)*(2:ℝ)^t+r+1 := by
  unfold Located at h
  push_cast at h
  rw [pow_add] at h
  constructor <;> nlinarith only [h.1,h.2]

private theorem parent_located {n t J r:ℕ} {z:ℝ}
    (hr:r<2^t) (h:Located (n+t) (J*2^t+r) z) : Located n J z := by
  obtain ⟨lo,up⟩:=parent_data h
  have rr : (r:ℝ)+1 ≤ (2:ℝ)^t:=by exact_mod_cast (show r+1 ≤ 2^t by omega)
  have pos : 0<(2:ℝ)^t:=by positivity
  constructor
  · apply le_of_mul_le_mul_right _ pos
    linarith only [lo,Nat.cast_nonneg (α:=ℝ) r]
  · apply le_of_mul_le_mul_right _ pos
    nlinarith only [up,rr]

private theorem parent_centered {n t J r:ℕ} {z:ℝ}
    (l:2^t ≤ 4*r) (u:4*(r+1) ≤ 3*2^t)
    (h:Located (n+t) (J*2^t+r) z) : Centered n J z := by
  obtain ⟨lo,up⟩:=parent_data h
  have ll : (2:ℝ)^t ≤ 4*r:=by exact_mod_cast l
  have uu : 4*((r:ℝ)+1) ≤ 3*(2:ℝ)^t:=by exact_mod_cast u
  have pos : 0<(2:ℝ)^t:=by positivity
  constructor <;> apply le_of_mul_le_mul_right _ pos <;> nlinarith only [lo,up,ll,uu]

private theorem block {z:ℝ} {N m i K:ℕ} (large:N ≤ m) (hi:i<2^(m+11))
    (loc:Located (m+11) i z)
    (center:∀ n j:ℕ,N ≤ n → j<2^n → Centered n j z → (mesh n j).b*(mesh n j).d ≤ 4*2^n)
    (prev:∀ j:ℕ,j<2^m → Located m j z → denMax (mesh m j)^2 ≤ K*2^m)
    (cap:4*2048^2 ≤ K) : denMax (mesh (m+11) i)^2 ≤ K*2^(m+11) := by
  let I:=i/2048
  let w:=i%2048
  have hw : w<2048:=Nat.mod_lt _ (by decide)
  have hi' : i<2^m*2048:=by simpa [pow_add] using hi
  have hI : I<2^m:=by dsimp [I];omega
  have eq : i=I*2^11+w:=by dsimp [I,w];omega
  have loc' : Located (m+11) (I*2^11+w) z:=eq ▸ loc
  have endbox : mesh (m+11) i=(short 11 w).act (mesh m I):=by
    rw [eq];exact mesh_word _ _ _ _ hw
  have W:=act_bound (short 11 w) (mesh m I)
  rw [endbox]
  rcases certificate ⟨w,hw⟩ with weak|⟨⟨k,hk⟩,witness⟩
  · have init:=prev I hI (parent_located (t:=11) hw loc')
    calc
      _  ≤  (weight (short 11 w)*denMax (mesh m I))^2:=Nat.pow_le_pow_left W 2
      _ = weight (short 11 w)^2*denMax (mesh m I)^2:=mul_pow .. 
      _  ≤  2048*(K*2^m):=Nat.mul_le_mul weak init
      _ = _:=by rw [pow_add];ring
  · let t:=2^(11-k)
    let j:=I*2^k+w/t
    have kt : 2^k*t=2048:=by
      dsimp [t];rw [←pow_add,show k+(11-k)=11 by omega];decide
    have tp : 0<t:=by dsimp [t];positivity
    have pre : w/t<2^k:=(Nat.div_lt_iff_lt_mul tp).mpr (by rw [kt];exact hw)
    have hj : j<2^(m+k):=by
      have e:=Nat.mul_le_mul_right (2^k) (show I+1 ≤ 2^m by omega)
      dsimp [j];rw [pow_add];rw [Nat.add_mul,Nat.one_mul] at e;omega
    have eqj : j*t+(w%t)=i:=by
      have rem : w/t*t+w%t=w:=by simpa only [Nat.mul_comm (w/t) t] using Nat.div_add_mod w t
      dsimp [j];rw [Nat.add_mul,Nat.mul_assoc,kt,Nat.add_assoc,rem];exact eq.symm
    have lv : Located ((m+k)+(11-k)) (j*2^(11-k)+w%t) z:=by
      rw [show m+k+(11-k)=m+11 by omega,show j*2^(11-k)+w%t=i from eqj];exact loc
    obtain ⟨pw,ll,uu⟩:=witness
    have middle:=center _ _ (by omega : N ≤ m+k) hj (parent_centered ll uu lv)
    have midbox : mesh (m+k) j=(short k (w/t)).act (mesh m I):=mesh_word _ _ _ _ pre
    obtain ⟨lower,upper⟩:=act_lower pw (mesh m I)
    rw [←midbox] at lower upper
    have ancestor : denMax (mesh m I)^2 ≤ 4*2^(m+k):=by
      rw [sq];exact (Nat.mul_le_mul lower upper).trans middle
    have depth : 2^(m+k) ≤ 2^(m+11):=Nat.pow_le_pow_right (by decide) (by omega)
    have maxw : weight (short 11 w) ≤ 2048:=weight_bound .. 
    calc
      _  ≤  (2048*denMax (mesh m I))^2:=Nat.pow_le_pow_left (W.trans (Nat.mul_le_mul_right _ maxw)) 2
      _ = 2048^2*denMax (mesh m I)^2:=mul_pow .. 
      _  ≤  2048^2*(4*2^(m+k)):=Nat.mul_le_mul_left _ ancestor
      _ = (4*2048^2)*2^(m+k):=by ring
      _  ≤  _:=Nat.mul_le_mul cap depth

theorem uniform_bound {z:ℝ} {N:ℕ}
    (center:∀ n j:ℕ,N ≤ n → j<2^n → Centered n j z → (mesh n j).b*(mesh n j).d ≤ 4*2^n) :
    ∃ K:ℕ,∀ n i:ℕ,i<2^n → Located n i z → denMax (mesh n i)^2 ≤ K*2^n := by
  let K:=max (2^(N+11)) (4*2048^2)
  refine ⟨K,fun n=>Nat.strong_induction_on n ?_⟩
  intro n ih i hi loc
  by_cases young : n<N+11
  · have h:=global_cap hi
    rw [sq]
    exact Nat.mul_le_mul (h.trans ((Nat.pow_le_pow_right (by decide) young.le).trans (le_max_left ..))) h
  · let m:=n-11
    have e : n=m+11:=by dsimp [m];omega
    have age : N ≤ m:=by dsimp [m];omega
    have less : m<n:=by omega
    rw [e] at hi loc ⊢
    exact block age hi loc center (ih m less) (le_max_right ..)

theorem bounded_witness {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ha:a∈Ioo (0:ℝ) (1/2)) (hb:b∈Ioo (0:ℝ) (1/2)) (ab:a<b) (fa:f a=a) (fb:f b=b) :
    ∃ z∈Icc a b,f z=z ∧ ∃ K:ℕ,∀ n i:ℕ,i<2^n → Located n i z → denMax (mesh n i)^2 ≤ K*2^n := by
  obtain ⟨z,hz,fz,slow⟩:=inward_fixed hf ha hb ab fa fb
  obtain ⟨N,center⟩:=inward_centered_bound hf (z:=z) ⟨ha.1.le.trans hz.1,by linarith [hz.2,hb.2]⟩ fz slow
  exact ⟨z,hz,fz,uniform_bound center⟩
#print axioms bounded_witness
end MinkowskiSeparation.CenterGrowth

