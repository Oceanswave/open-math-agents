import Mathlib
namespace MinkowskiSeparation.LevelTest

theorem dyadic_period_factor (q:ℕ) (hp:0<q):∃e d:ℕ,0<d ∧ q∣2^e*(2^d-1):=by
  let steps:ℕ→Fin q:=fun n=>⟨2^n%q,Nat.mod_lt _ hp⟩
  obtain ⟨a,b,hne,h⟩:=Finite.exists_ne_map_eq_of_infinite steps
  have finish {a b:ℕ} (lt:a<b) (eq:steps a=steps b):∃e d:ℕ,0<d ∧ q∣2^e*(2^d-1):=by
    have mod_:(2^a:ℕ)≡2^b [MOD q]:=congrArg Fin.val eq
    have dvd: q ∣ 2^b-2^a := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right (by decide) lt.le)).mp mod_
    refine ⟨a,b-a,by omega,?_⟩
    rwa [Nat.mul_sub,Nat.mul_one,←pow_add,Nat.add_sub_of_le lt.le]
  rcases lt_or_gt_of_ne hne with lt|gt
  · exact finish lt h
  · exact finish gt h.symm

theorem rational_word {p q:ℕ} (fit:p<q):
    ∃e j d i:ℕ, j<2^e ∧ 0<d ∧ i<2^d ∧
      (p:ℝ)/q= ((j:ℝ)+(i:ℝ)/((2:ℝ)^d-1))/(2:ℝ)^e:=by
  obtain ⟨e,d,dp,k,eq⟩:=dyadic_period_factor q (by omega)
  let B:ℕ:=2^d-1
  have big:1<(2:ℕ)^d:=one_lt_pow₀ (by decide) (by omega)
  have bp:0<B:=by dsimp [B];omega
  have kp:0<k:=by
    by_contra! h
    have kz:k=0:=by omega
    rw [kz,Nat.mul_zero] at eq
    exact (Nat.mul_pos (Nat.two_pow_pos _) bp).ne' eq
  have cap:p*k<2^e*B:=by rw [eq];exact Nat.mul_lt_mul_of_pos_right fit kp
  have bound:p*k/B<2^e:=(Nat.div_lt_iff_lt_mul bp).mpr (by simpa only [Nat.mul_comm] using cap)
  have rem:p*k%B<B:=Nat.mod_lt _ bp
  refine ⟨e,p*k/B,d,p*k%B,bound,dp,rem.trans (show B<2^d from by dsimp [B];omega),?_⟩
  have add:=Nat.mod_add_div (p*k) B
  have eb:((2:ℝ)^e)*(B:ℝ)=(q:ℝ)*k:=by exact_mod_cast eq
  have parts:((p*k%B:ℕ):ℝ)+(B:ℝ)*(p*k/B:ℕ)=(p:ℝ)*k:=by exact_mod_cast add
  have BR:(B:ℝ)=(2:ℝ)^d-1:=by dsimp [B];rw [Nat.cast_sub (by omega),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  rw [←BR]
  have qp:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have BP:0<(B:ℝ):=by exact_mod_cast bp
  field_simp [qp.ne',BP.ne']
  linear_combination (p:ℝ)*eb-(q:ℝ)*parts
#print axioms dyadic_period_factor
#print axioms rational_word
end MinkowskiSeparation.LevelTest
