import CommonContactSlope
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
noncomputable section

def blockError (s:ℕ→Bool) (α:ℝ) (p r:ℕ):ℝ:=(subcounts (zeroPrefix s) p r:ℝ)-(r:ℝ)*α

theorem error_join (s:ℕ→Bool) (α:ℝ) (p r t:ℕ):
    blockError s α p (r+t)=blockError s α p r+blockError s α (p+r) t:=by
  unfold blockError;rw [←subcounts_join,Int.cast_add,Nat.cast_add];ring

theorem error_bounded_by_length (s:ℕ→Bool) {α:ℝ} (nn:0≤α) (cap:α≤1) (p r:ℕ):
    |blockError s α p r|≤r:=by
  have counts:0 ≤ subcounts (zeroPrefix s) p r ∧ subcounts (zeroPrefix s) p r≤r:=by
    induction r with
    | zero=>simp [subcounts]
    | succ r ih=>
      have cut:=zero_delta s p r
      split at cut <;> omega
  have u:(0:ℝ)≤(subcounts (zeroPrefix s) p r:ℝ):=by exact_mod_cast counts.1
  have v:(subcounts (zeroPrefix s) p r:ℝ)≤(r:ℝ):=by exact_mod_cast counts.2
  unfold blockError;rw [abs_le]
  have a:=mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg r (α:=ℝ))
  have b:=mul_nonneg (Nat.cast_nonneg r (α:=ℝ)) nn
  constructor <;> linarith

theorem unit_error_if_round {s:ℕ→Bool} {α:ℝ} {p r:ℕ}
    (hit:subcounts (zeroPrefix s) p r=⌊(r:ℝ)*α⌋ ∨ subcounts (zeroPrefix s) p r=⌈(r:ℝ)*α⌉):
    |blockError s α p r|≤1:=by
  unfold blockError;rcases hit with e|e <;> rw [e,abs_le]
  · constructor <;> linarith only [Int.floor_le ((r:ℝ)*α),Int.lt_floor_add_one ((r:ℝ)*α)]
  · constructor <;> linarith only [Int.le_ceil ((r:ℝ)*α),Int.ceil_lt_add_one ((r:ℝ)*α)]

theorem long_block_bound {s:ℕ→Bool} {α:ℝ} (nn:0≤α) (cap:α≤1) {h T:ℕ} (hp:0 < h)
    (small:∀p≥T,∀r≤h,|blockError s α p r|≤1) (p N:ℕ) (nt:T≤N):
    |blockError s α p N|≤(T:ℝ)+(N:ℝ)/h+1:=by
  have tiles (b:ℕ) (bt:T≤b) (k:ℕ):|blockError s α b (h*k)|≤(k:ℝ):=by
    induction k with
    | zero=>simp [blockError,subcounts]
    | succ k ih=>
      rw [Nat.mul_succ,error_join]
      have both:=abs_add_le (blockError s α b (h*k)) (blockError s α (b+h*k) h)
      have one:=small (b+h*k) (by omega) h le_rfl
      push_cast
      linarith only [both,one,ih]
  let k:=(N-T)/h
  let r:=(N-T)%h
  have part:h*k+r=N-T:=Nat.div_add_mod _ _
  have rl:r≤h:=(Nat.mod_lt _ hp).le
  have tail:T+(h*k+r)=N:=by omega
  have ke:h*k≤N:=by omega
  have kbound:(k:ℝ)≤(N:ℝ)/h:=by
    apply (le_div_iff₀ (by exact_mod_cast hp : (0:ℝ) < h)).mpr
    exact_mod_cast (Nat.mul_comm h k ▸ ke)
  have bt:T≤p+T:=by omega
  have a:=error_bounded_by_length s nn cap p T
  have b:=tiles (p+T) bt k
  have c:=small (p+T+h*k) (by omega) r rl
  have eq:blockError s α p N=blockError s α p T+(blockError s α (p+T) (h*k)+blockError s α (p+T+h*k) r):=by
    conv_lhs=>rw [←tail,error_join,error_join]
  rw [eq]
  linarith only [a,b,c,kbound,abs_add_le (blockError s α p T) (blockError s α (p+T) (h*k)+blockError s α (p+T+h*k) r),
    abs_add_le (blockError s α (p+T) (h*k)) (blockError s α (p+T+h*k) r)]

#print axioms long_block_bound
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

