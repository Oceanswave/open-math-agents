import MediantFanEnvelope
namespace MinkowskiSeparation.Bisection.FanDecision
open MinkowskiSeparation.Bisection
open private MinkowskiSeparation.Bisection.FanDecision.den_cast from MediantFanEnvelope

theorem qpos (n:ℕ):0 < (medDen n:ℤ):=by
  rw [MinkowskiSeparation.Bisection.FanDecision.den_cast]
  exact add_pos (den_positive n).1 (den_positive n).2

theorem epos (n:ℕ):0 < outerDen (registers n):=by
  unfold outerDen
  split <;> first | exact (den_positive n).1 | exact (den_positive n).2

theorem edge_pos (n i:ℕ):0 < edgeDen n i:=by
  unfold edgeDen
  exact add_pos_of_pos_of_nonneg (epos n) (mul_nonneg (Nat.cast_nonneg _) (qpos n).le)

theorem edge_next (n i:ℕ):edgeDen n (i+1)=edgeDen n i+medDen n:=by
  simp only [edgeDen,Nat.cast_add,Nat.cast_one];ring

def down (n j i:ℕ):Prop:=edgeDen n i*edgeDen n (i+1) ≤ (2:ℤ)^(18+n+i+j)
instance (n j i:ℕ):Decidable (down n j i):=by unfold down;infer_instance

private theorem advance {q d S:ℝ} (hq:0 < q) (hd:0 < d) (hs:0 < S):
    1/(q*(d+q))-1/(2*S) ≤ 1/(q*d)-1/S ↔ d*(d+q) ≤ 2*S:=by
  have t:0 < d+q:=add_pos hd hq
  have id:(1/(q*d)-1/S)-(1/(q*(d+q))-1/(2*S))=
      (2*S-d*(d+q))/(2*S*d*(d+q)):=by field_simp;ring
  rw [←sub_nonneg,id,le_div_iff₀ (by positivity),zero_mul,sub_nonneg]

private theorem ascend {q d S:ℝ} (hq:0 < q) (hd:0 < d) (hs:0 < S):
    1/(q*d)-1/S ≤ 1/(q*(d+q))-1/(2*S) ↔ 2*S ≤ d*(d+q):=by
  have t:0 < d+q:=add_pos hd hq
  have id:(1/(q*(d+q))-1/(2*S))-(1/(q*d)-1/S)=
      (d*(d+q)-2*S)/(2*S*d*(d+q)):=by field_simp;ring
  rw [←sub_nonneg,id,le_div_iff₀ (by positivity),zero_mul,sub_nonneg]

private theorem double_pow (R:Type*) [CommSemiring R] (n i j:ℕ):
    (2:R)^(18+n+i+j)=2*(2:R)^(17+n+(i+j)):=by
  rw [show 18+n+i+j=(17+n+(i+j))+1 by omega,pow_succ,mul_comm]

theorem decreases (n i j:ℕ):lowerEnvelope n (i+1) j ≤ lowerEnvelope n i j ↔ down n j i:=by
  have q:0 < (medDen n:ℝ):=by exact_mod_cast qpos n
  have d:0 < (edgeDen n i:ℝ):=by exact_mod_cast edge_pos n i
  unfold lowerEnvelope down
  rw [edge_next,Int.cast_add,Int.cast_natCast,show 17+n+(i+1+j)=18+n+i+j by omega,
    double_pow ℝ,advance q d (by positivity),←double_pow ℝ]
  exact_mod_cast (Iff.rfl : _ ↔ _)

theorem increases (n i j:ℕ):
    lowerEnvelope n i j ≤ lowerEnvelope n (i+1) j ↔ (2:ℤ)^(18+n+i+j) ≤ edgeDen n i*edgeDen n (i+1):=by
  have q:0 < (medDen n:ℝ):=by exact_mod_cast qpos n
  have d:0 < (edgeDen n i:ℝ):=by exact_mod_cast edge_pos n i
  unfold lowerEnvelope
  rw [edge_next,Int.cast_add,Int.cast_natCast,show 17+n+(i+1+j)=18+n+i+j by omega,
    double_pow ℝ,ascend q d (by positivity),←double_pow ℝ]
  exact_mod_cast (Iff.rfl : _ ↔ _)

theorem down_next {n i j:ℕ} (late:2 ≤ i) (h:down n j i):down n j (i+1):=by
  have b:(2:ℤ)*(medDen n:ℤ) ≤ (i:ℤ)*medDen n:=
    mul_le_mul_of_nonneg_right (by exact_mod_cast late) (qpos n).le
  have comp:edgeDen n ((i+1)+1) ≤ 2*edgeDen n i:=by
    rw [edge_next,edge_next]
    have e:=epos n
    dsimp only [edgeDen]
    linarith only [b,e]
  have mul:=mul_le_mul_of_nonneg_left comp (edge_pos n (i+1)).le
  unfold down at h ⊢
  rw [show 18+n+(i+1)+j=(18+n+i+j)+1 by omega,pow_succ]
  nlinarith only [mul,h]

theorem down_later {n i j:ℕ} (late:2 ≤ i) (h:down n j i) {t:ℕ} (it:i ≤ t):down n j t:=by
  induction t,it using Nat.le_induction with
  | base=>exact h
  | succ t it ih=>exact down_next (by omega) ih

theorem peak_bound {n j p:ℕ} (late:2 ≤ p) (dp:down n j p)
    (first:∀ i:ℕ,2 ≤ i → i < p → ¬down n j i) {t:ℕ} (ht:2 ≤ t):
    lowerEnvelope n t j ≤ lowerEnvelope n p j:=by
  by_cases tp:t ≤ p
  · have bound (k:ℕ) (lo:t ≤ k) (hi:k ≤ p):lowerEnvelope n t j ≤ lowerEnvelope n k j:=by
      induction k,lo using Nat.le_induction with
      | base=>rfl
      | succ k tk rec=>exact (rec (by omega)).trans ((increases ..).mpr
          (le_of_lt (lt_of_not_ge (first k (by omega) (by omega)))))
    exact bound p tp le_rfl
  · have bound (k:ℕ) (pk:p ≤ k):lowerEnvelope n k j ≤ lowerEnvelope n p j:=by
      induction k,pk using Nat.le_induction with
      | base=>rfl
      | succ k pk rec=>exact ((decreases ..).mpr (down_later late dp pk)).trans rec
    exact bound t (by omega)

#print axioms decreases
#print axioms peak_bound
end MinkowskiSeparation.Bisection.FanDecision


