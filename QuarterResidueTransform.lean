import CosetHeatDuality
namespace PowerfulEuclid.TwistSymbols
open ZMod Complex Finset
noncomputable def phase (b:ℕ) [NeZero b] (n:ℤ):ℂ:=ZMod.stdAddChar (n:ZMod b)

theorem phase_add (b:ℕ) [NeZero b] (n m:ℤ):phase b (n+m)=phase b n*phase b m:=by simp only [phase,Int.cast_add,AddChar.map_add_eq_mul]
theorem phase_four_split {b k:ℕ} [NeZero b] (eq:b=4*k+1) (N:ℤ):
    phase (4*b) N=phase 4 N*phase b (-(k:ℤ)*N):=by
  dsimp only [phase]
  rw [ZMod.stdAddChar_coe,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe,←Complex.exp_add]
  congr 1
  have E:(b:ℂ)=4*k+1:=by exact_mod_cast eq
  have B:(b:ℂ)≠0:=by exact_mod_cast NeZero.ne b
  push_cast
  field_simp
  rw [E];ring

theorem phase_half_four (j:ℤ):phase 4 (2*j)=if Even j then 1 else -1:=by
  rcases Int.even_or_odd j with e|o
  · obtain ⟨m,h⟩:=e
    rw [if_pos (show Even j from ⟨m,h⟩),h]
    have Z:((2*(m+m):ℤ):ZMod 4)=0:=by push_cast;rw [←two_mul,←mul_assoc,show (2:ZMod 4)*2=0 by decide,zero_mul]
    simp only [phase,Z,AddChar.map_zero_eq_one]
  · rw [if_neg (Int.not_even_iff_odd.mpr o)]
    obtain ⟨m,h⟩:=o
    have R:((2*j:ℤ):ZMod 4)=2:=by rw [h];push_cast;rw [mul_add,←mul_assoc,show (2:ZMod 4)*2=0 by decide,zero_mul,zero_add,mul_one]
    unfold phase
    rw [R,show (2:ZMod 4)=((2:ℤ):ZMod 4) by rfl,ZMod.stdAddChar_coe]
    norm_num only [Nat.cast_ofNat,Int.cast_ofNat,Int.cast_natCast]
    rw [show 2*(Real.pi:ℂ)*I*2/4=Real.pi*I by ring,Complex.exp_pi_mul_I]

theorem double_period_sum {b:ℕ} [NeZero b] (odd:b%2=1) (j:ℤ) (g:ZMod b→ℂ):
    ∑ v∈range (2*b),phase 4 (2*(j*v))*g (v:ZMod b)=
      if Even j then 2*∑v∈range b,g (v:ZMod b) else 0:=by
  rw [show 2*b=b+b by omega,Finset.sum_range_add]
  by_cases e:Even j
  · rw [if_pos e]
    simp only [phase_half_four,Even.mul_right e,if_true,one_mul,Nat.cast_add,ZMod.natCast_self,zero_add]
    rw [two_mul]
  · rw [if_neg e]
    rw [←Finset.sum_add_distrib]
    apply sum_eq_zero
    intro v _
    have O:Odd j:=Int.not_even_iff_odd.mp e
    have B:Odd (b:ℤ):=by exact_mod_cast Nat.odd_iff.mpr odd
    have D:Even (j*((b+v:ℕ):ℤ)) ↔ ¬Even (j*(v:ℤ)):=by
      rw [Nat.cast_add]
      simp only [Int.even_mul,e,false_or,Int.even_add,Int.not_even_iff_odd.mpr B,false_iff]
    rw [Nat.cast_add] at D
    simp only [phase_half_four,Nat.cast_add,ZMod.natCast_self,zero_add,D]
    by_cases hv:Even (j*(v:ℤ)) <;> simp [hv]

theorem sum_fin_residues {b:ℕ} [NeZero b] (g:ZMod b→ℂ):
    (∑v∈range b,g (v:ZMod b))=∑x:ZMod b,g x:=by
  cases b with
  | zero=>exact (NeZero.ne 0 rfl).elim
  | succ n=>
    rw [←Fin.sum_univ_eq_sum_range (fun v:ℕ=>g (v:ZMod (n+1))) (n+1)]
    apply sum_congr rfl
    intro v _
    congr 1
    exact ZMod.natCast_zmod_val (n:=n+1) v
#print axioms phase_four_split
#print axioms double_period_sum
end PowerfulEuclid.TwistSymbols
