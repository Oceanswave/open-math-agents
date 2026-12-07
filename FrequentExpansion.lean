import DigitBlocks
namespace MinkowskiLocalSlopes.Mesh.Blocks

theorem area_ancestor (n r j : ℕ) : area n (j/2^r)≤area (n+r) j := by
  let d:=j%2^r
  have room : d<2^r := Nat.mod_lt _ (Nat.two_pow_pos r)
  have eq : 2^r*(j/2^r)+d=j := Nat.div_add_mod j _
  have h:=at_block r n (j/2^r) d room
  rw [eq] at h
  have grow:=gain_le r d (den n (j/2^r)) (den n (j/2^r+1))
  have one : 0<gain r d := by simp [gain]
  change _ ≤ ((mat r d).act (ds n (j/2^r))).1*((mat r d).act (ds n (j/2^r))).2 at grow
  rw [←h] at grow
  exact (Nat.le_mul_of_pos_left _ one).trans grow

private theorem scale_next {k : ℕ} (hk : 2≤k) :
    (k+2)^8≤16*(k+1)^8 := by
  have b : 3*(k+2)≤4*(k+1) := by omega
  have exp:=Nat.pow_le_pow_left b 8
  rw [Nat.mul_pow,Nat.mul_pow] at exp
  have scaled : 3^8*(k+2)^8≤3^8*(16*(k+1)^8) := calc
    _ ≤ 4^8*(k+1)^8 := exp
    _ ≤ (3^8*16)*(k+1)^8 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left scaled (by decide)

theorem scale_bound (k : ℕ) (big : 256≤k) : (396*(k+1))^8*2^395<2^(4*k) := by
  induction k,big using Nat.le_induction with
  | base=>decide +kernel
  | succ k prev ih=>
    rw [show 4*(k+1)=4*k+4 by omega,pow_add]
    have f:=scale_next (show 2≤k by omega)
    calc
      (396*(k+1+1))^8*2^395 ≤ 396^8*(16*(k+1)^8)*2^395 := by
        rw [Nat.mul_pow]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ f)
      _ = ((396*(k+1))^8*2^395)*2^4 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem frequent_expands {n j : ℕ} (large : 101376≤n)
    (freq : ∀ i<64,n/396≤(digits (n/6) (j/2^(n%6))).count i) :
    (n+1)^8*2^n<area n j := by
  let k:=n/396
  have lo : 256≤k := by dsimp [k];omega
  have nh : n≤396*k+395 := by dsimp [k];omega
  have ub : n+1≤396*(k+1) := by omega
  have count:=frequency_growth freq
  have step:=area_ancestor (6*(n/6)) (n%6) j
  rw [Nat.div_add_mod] at step
  apply lt_of_lt_of_le _ (count.trans step)
  change _<2^(400*k)
  calc
    _ ≤ (396*(k+1))^8*2^(396*k+395) := Nat.mul_le_mul (Nat.pow_le_pow_left ub 8) (Nat.pow_le_pow_right (by decide) nh)
    _ = ((396*(k+1))^8*2^395)*2^(396*k) := by rw [pow_add];ring
    _ < 2^(4*k)*2^(396*k) := Nat.mul_lt_mul_of_pos_right (scale_bound _ lo) (Nat.two_pow_pos _)
    _ = _ := by rw [←pow_add];congr 1;omega
end MinkowskiLocalSlopes.Mesh.Blocks
