import NormalCrossing
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Filter Set Finset
open scoped Topology

private theorem frequency_lower {y:ℝ} (normal:SimplyNormal64 y):
    ∃ N:ℕ,∀ n:ℕ,N ≤ n → ∀ i:Fin 64,n/390 ≤ wordFrequency y n i:=by
  have each (i:Fin 64):∃ M:ℕ,∀ m≥M,(1/65:ℝ) < (base64Count y m i:ℝ)/m:=
    eventually_atTop.mp ((normal i).eventually_const_lt (by norm_num : (1/65:ℝ) < 1/64))
  choose cutoff all using each
  refine ⟨6*(Finset.univ.sup cutoff+1),?_⟩
  intro n hn i
  have limit:cutoff i ≤ Finset.univ.sup cutoff:=Finset.le_sup (Finset.mem_univ i)
  have mpos:0 < n/6:=by omega
  have h:=all i (n/6) (by omega)
  have prod:((n/6:ℕ):ℝ) < 65*base64Count y (n/6) i:=by
    have t:=(lt_div_iff₀ (by exact_mod_cast mpos : (0:ℝ) < (n/6:ℕ))).mp h
    linarith only [t]
  have zz:n/6 < 65*base64Count y (n/6) i:=by exact_mod_cast prod
  rw [count_prefix]
  omega

theorem normal_area {y:ℝ} (normal:SimplyNormal64 y):
    ∃ N:ℕ,∀ n:ℕ,N ≤ n → 4*(n+1)^8*2^(n+n/100) < area n (indexAt y n):=by
  obtain ⟨N,all⟩:=frequency_lower normal
  refine ⟨max N 99840,?_⟩
  intro n large
  let K:=n/390
  have big:256 ≤ K:=by dsimp [K];omega
  have count:∀ i<64,K ≤ (digits (n/6) (indexAt y n/2^(n%6))).count i:=by
    intro i hi;exact all n ((le_max_left _ _).trans large) ⟨i,hi⟩
  have low:=frequency_growth count
  have fin:=area_ancestor (6*(n/6)) (n%6) (indexAt y n)
  rw [Nat.div_add_mod] at fin
  apply lt_of_lt_of_le _ (low.trans fin)
  have nle:n+1 ≤ 396*(K+1):=by dsimp [K];omega
  have expo:n+n/100+2 ≤ 396*K+395:=by dsimp [K] at *;omega
  calc
    4*(n+1)^8*2^(n+n/100)=(n+1)^8*2^(n+n/100+2):=by rw [pow_add];ring
    _ ≤ (396*(K+1))^8*2^(396*K+395):=Nat.mul_le_mul (Nat.pow_le_pow_left nle _) (Nat.pow_le_pow_right (by decide) expo)
    _ = ((396*(K+1))^8*2^395)*2^(396*K):=by rw [pow_add];ring
    _ < 2^(4*K)*2^(396*K):=Nat.mul_lt_mul_of_pos_right (scale_bound K big) (by positivity)
    _ = 2^(400*K):=by rw [←pow_add];congr 1;omega

theorem normal_neighbor_area {y:ℝ} (normal:SimplyNormal64 y) (yp:0 ≤ y) (yu:y < 1):
    ∃ N:ℕ,∀ n:ℕ,N ≤ n → ∀ j:ℕ,j < 2^n → j ≤ indexAt y n+4 → indexAt y n ≤ j+4 →
      4*2^(n+n/100) < area n j:=by
  obtain ⟨N,all⟩:=normal_area normal
  refine ⟨N,?_⟩
  intro n late j hi ji ij
  let i:=indexAt y n
  have ib:i < 2^n:=by
    apply (Nat.floor_lt (mul_nonneg (by positivity : (0:ℝ) ≤ 2^n) yp)).mpr
    push_cast
    simpa using mul_lt_mul_of_pos_left yu (by positivity : (0:ℝ) < 2^n)
  have a:=close_four ib.le hi.le ij ji
  have b:=close_four (n:=n) (i:=i+1) (j:=j+1) (by omega) (by omega) (by omega) (by omega)
  have cap:area n i ≤ (n+1)^8*area n j:=by
    calc
      area n i ≤ ((n+1)^4*den n j)*((n+1)^4*den n (j+1)):=Nat.mul_le_mul a b
      _ = _:=by unfold area;ring
  have bound:=lt_of_lt_of_le (all n late) cap
  by_contra! bad
  have z:=Nat.mul_le_mul_left ((n+1)^8) bad
  nlinarith only [bound,z]
#print axioms normal_neighbor_area
end MinkowskiLocalSlopes.Mesh.Blocks

