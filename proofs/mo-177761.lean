import OMAStatements.S_mo_177761
import Mathlib

-- Credit: @Oceanswave
/-! Over a finite field `K` of cardinality `q`, the polynomial `h = X ^ q - X` splits completely
into linear factors `X - C a` for `a : K`. Any root `a` of `f` in `K` makes `X - C a` divide
`gcd f h`, giving positive degree; conversely, if `gcd f h` has positive degree, then as a
divisor of the splitting polynomial `h` it also splits and therefore has a root `a : K`, which
is also a root of `f`. -/

namespace OMA.RefutB43_mo_177761

open Polynomial

private lemma exists_root_iff_gcd_natDegree_pos
    (K : Type) [Field K] [Fintype K] [DecidableEq K] (f : K[X]) :
    (∃ a : K, f.eval a = 0) ↔ 0 < (gcd f (X ^ (Fintype.card K) - X)).natDegree := by
  let h : K[X] := X ^ (Fintype.card K) - X
  have hh0 : h ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  have hhsplit : h.Splits := by
    dsimp only [h]
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X K, ← Finset.card_def,
      Finset.card_univ, FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]
  have hg0 : gcd f h ≠ 0 := fun hzero => hh0 ((gcd_eq_zero_iff f h).mp hzero).2
  constructor
  · rintro ⟨a, ha⟩
    have h1 : X - C a ∣ f := dvd_iff_isRoot.mpr ha
    have h2 : X - C a ∣ h := by
      dsimp only [h]
      rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero, FiniteField.pow_card]
    have h3 : X - C a ∣ gcd f h := dvd_gcd h1 h2
    have hle : (X - C a).natDegree ≤ (gcd f h).natDegree := natDegree_le_of_dvd h3 hg0
    rw [natDegree_X_sub_C] at hle
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one hle
  · intro hdeg
    have hgsplit : (gcd f h).Splits := hhsplit.of_dvd hh0 (gcd_dvd_right f h)
    have hroots_ne : (gcd f h).roots ≠ 0 := hgsplit.roots_ne_zero (Nat.ne_of_gt hdeg)
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
    have hroot_g : (gcd f h).eval a = 0 := (mem_roots hg0).mp ha
    obtain ⟨r, hr⟩ := gcd_dvd_left f h
    refine ⟨a, ?_⟩
    rw [hr, eval_mul, hroot_g, zero_mul]

end OMA.RefutB43_mo_177761

theorem OMA.solution : type_of% @OMA.S_mo_177761.main :=
  OMA.RefutB43_mo_177761.exists_root_iff_gcd_natDegree_pos
