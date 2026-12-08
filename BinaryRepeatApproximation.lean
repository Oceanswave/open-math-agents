import ContactBadApproximation
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set Bisection MinkowskiLocalSlopes.Mesh

theorem identical_blocks {x:ℝ} (xp:0≤x) {a b t:ℕ}
    (eq:block (bit x) a t=block (bit x) b t):
    |((2:ℝ)^b*x-address x b)-((2:ℝ)^a*x-address x a)| < 1/(2:ℝ)^t:=by
  let w:ℝ:=(block (bit x) b t:ℕ)
  have bounds (u:ℕ) (id:block (bit x) u t=block (bit x) b t):
      w≤(2:ℝ)^t*((2:ℝ)^u*x-address x u) ∧ (2:ℝ)^t*((2:ℝ)^u*x-address x u) < w+1:=by
    obtain ⟨L,R⟩:=cell_address xp (u+t)
    rw [block_address xp,id,pow_add] at L R
    push_cast at L R
    dsimp [w]
    constructor <;> linarith only [L,R]
  obtain ⟨A,B⟩:=bounds a eq
  obtain ⟨C,D⟩:=bounds b rfl
  rw [abs_lt]
  have P:0 < (2:ℝ)^t:=by positivity
  constructor
  · rw [neg_div',div_lt_iff₀ P]
    linarith only [B,C]
  · apply (lt_div_iff₀ P).mpr
    linarith only [A,D]

theorem repeating_rational {x:ℝ} (xp:0≤x) {a b t:ℕ} (ab:a < b)
    (eq:block (bit x) a t=block (bit x) b t):
    ∃ p:ℤ,∃ q:ℕ,0 < q ∧ q=2^b-2^a ∧ (q:ℝ)^2*|x-(p:ℝ)/q| < (2:ℝ)^b/(2:ℝ)^t:=by
  let q:=2^b-2^a
  let p:ℤ:=(address x b:ℤ)-address x a
  have gt:(2:ℕ)^a < 2^b:=Nat.pow_lt_pow_right (by decide) ab
  have qp:0 < q:=Nat.sub_pos_of_lt gt
  have qt:(q:ℝ)=(2:ℝ)^b-2^a:=by dsimp only [q];rw [Nat.cast_sub gt.le];push_cast;rfl
  have qr:0 < (q:ℝ):=by exact_mod_cast qp
  have pr:(p:ℝ)=(address x b:ℝ)-address x a:=by simp [p]
  have dif:=identical_blocks xp eq
  have R:|(q:ℝ)*x-p| < 1/(2:ℝ)^t:=by
    rw [qt,pr];convert dif using 2 <;> ring
  have Q:(q:ℝ)≤(2:ℝ)^b:=by rw [qt];linarith [show (0:ℝ)≤2^a by positivity]
  have Qx:|(q:ℝ)*x-p|=(q:ℝ)*|x-(p:ℝ)/q|:=by
    have factor:(q:ℝ)*x-p=q*(x-(p:ℝ)/q):=by field_simp
    rw [factor,abs_mul,abs_of_pos qr]
  rw [Qx] at R
  have bound:=mul_lt_mul_of_pos_left R qr
  have bound':=(mul_le_mul_of_nonneg_right Q (show (0:ℝ)≤1/(2:ℝ)^t by positivity))
  refine ⟨p,q,qp,rfl,?_⟩
  calc _=(q:ℝ)*(q*|x-(p:ℝ)/q|):=by ring
       _ < (2:ℝ)^b*(1/2^t):=bound.trans_le bound'
       _ = _:=by ring

theorem bounded_repeat_excess {x:ℝ} (xp:0≤x) (bad:BadlyApproximable x):
    ∃ C:ℕ,∀ a b t:ℕ,a < b → block (bit x) a t=block (bit x) b t → t < b+C:=by
  obtain ⟨c,cp,all_⟩:=bad
  obtain ⟨C,large⟩:=pow_unbounded_of_one_lt (1/c) (by norm_num : (1:ℝ) < 2)
  refine ⟨C,?_⟩
  intro a b t ab eq
  obtain ⟨p,q,qp,_,h⟩:=repeating_rational xp ab eq
  have H:= (lt_div_iff₀ (show 0 < (2:ℝ)^t by positivity)).mp ((all_ p q qp).trans_lt h)
  by_contra! late
  have scale:(2:ℝ)^(b+C)≤2^t:=pow_le_pow_right₀ (by norm_num) late
  rw [pow_add] at scale
  have low:1 < (2:ℝ)^C*c:=(div_lt_iff₀ cp).mp large
  have h1:=mul_le_mul_of_nonneg_left scale cp.le
  have h2:=mul_lt_mul_of_pos_left low (show 0 < (2:ℝ)^b by positivity)
  linarith only [H,h1,h2]

#print axioms identical_blocks
#print axioms repeating_rational
#print axioms bounded_repeat_excess
end MinkowskiSeparation.MixedGrowth.Chords

