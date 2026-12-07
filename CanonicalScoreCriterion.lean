import SignedBlockScore
namespace MinkowskiSeparation.Bisection
open MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump MinkowskiLocalSlopes.Mesh.Blocks

set_option maxRecDepth 100000
private theorem anchor_margin:6*2^(3000000+429734) < pathArea 2999984:=by
  have eq:=locked_product (a:=2999984) locked3000000 (by decide +kernel)
  rw [←area_cast] at eq
  have raw:6*(2:ℤ)^(3000000+429734) < (cell3000000.b:ℤ)*cell3000000.d:=by decide +kernel
  rw [←eq] at raw
  exact_mod_cast raw

private theorem area_mono:Monotone pathArea:=by
  intro a b h
  have v:=denProduct_mono h
  rw [←area_cast,←area_cast] at v
  exact_mod_cast v

private theorem score_margin {N B C S P Q:ℕ} (exp_bound:N*8 ≤ (B+C)*8+S)
    (base:6*2^(B+C) < P) (grow:2^S*P^8 ≤ Q^8):6*2^N < Q:=by
  have val:(6*2^N)^8 < Q^8:=calc
    (6*2^N)^8=6^8*2^(N*8):=by rw [mul_pow,pow_mul]
    _ ≤ 6^8*2^((B+C)*8+S):=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) exp_bound)
    _ = 2^S*(6*2^(B+C))^8:=by rw [pow_add,mul_pow,pow_mul];ring
    _ < 2^S*P^8:=Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left base (by decide)) (by positivity)
    _ ≤ _:=grow
  by_contra! bad
  exact (not_lt_of_ge (Nat.pow_le_pow_left bad 8)) val

private theorem convert_nat (n:ℕ) (h:6*2^(16+n) < pathArea n):6*(2:ℤ)^(16+n) < denProduct n:=by
  rw [←area_cast];exact_mod_cast h

theorem five_of_score (good:∀ m:ℕ,48*m ≤ 3437832+scoreFrom 2999984 m):
    type_of% @OMA.S_oeis_a048820.main:=by
  apply five_of_later_area
  intro n late
  let m:=(n-2999984)/6
  let r:=(n-2999984)%6
  have split_n:16+n=3000000+6*m+r:=by dsimp [m,r];omega
  have rb:r ≤ 5:=by dsimp [r];omega
  have exponent:(16+n)*8 ≤ (3000000+429734)*8+scoreFrom 2999984 m:=by
    have h:=good m;omega
  apply convert_nat n
  apply score_margin exponent anchor_margin
  exact (score_growth 2999984 m).trans (Nat.pow_le_pow_left (area_mono (by omega)) 8)

theorem score_deficit_of_counterexample (h:¬(type_of% @OMA.S_oeis_a048820.main)):
    ∃ m:ℕ,3437832+scoreFrom 2999984 m < 48*m:=by
  by_contra! all
  exact h (five_of_score all)

theorem block_score_sum:3100 < ((List.range 64).map (fun i=>Nat.log 2 ((gain 6 i)^8))).sum:=by decide +kernel
#print axioms five_of_score
#print axioms score_deficit_of_counterexample
#print axioms block_score_sum
end MinkowskiSeparation.Bisection

