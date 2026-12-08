import RauzyRepeatCutoff
import UpperSupportTails
import ContractingSecant
open private MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy.same_coding from RauzyBoundarySymbols
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

theorem suffix_label_order {x:ℝ} (xp:0≤x) {k a:ℤ} {m L:ℕ} (kp:0<k) (kl:k<(L:ℤ)) (det:k*(m:ℤ)+1=a*(L:ℤ))
    {H:ℕ→ℤ} (read_:∀b t:ℕ,t<L → profile k L (H b) t=subcounts (zeroPrefix (bit x)) b t)
    {u v:ℕ} (up:H u=k) (down:H v=k-1):suffixValue x u < suffixValue x v:=by
  have two:2≤L:=by omega
  let d:=L-2
  have len:(d:ℤ)=(L:ℤ)-2:=by dsimp[d];omega
  have c:=((short_collision kp kl det (h:=k-1) (g:=k) (by omega) (by omega) kp.le kl (by omega)).mpr ⟨rfl,rfl⟩)
  have counts(t:ℕ) (fit:t≤d):subcounts (zeroPrefix (bit x)) u t=subcounts (zeroPrefix (bit x)) v t:=by
    rw [←read_ u t (by omega),←read_ v t (by omega),up,down]
    exact (c t (by positivity) (by omega)).symm
  have common:block (bit x) u d=block (bit x) v d:=by
    apply block_of_agreement;intro j jl
    exact same_digit (counts j jl.le) (counts (j+1) (by omega))
  obtain ⟨left,right⟩:=late_symbol kp kl
  have symb (b:ℕ):increment (zeroPrefix (bit x)) (b+d)=(if bit x (b+d) then 0 else 1):=by
    unfold increment;rw [zeroPrefix];ring
  have U:=MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy.same_coding two (read_ u)
  have V:=MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy.same_coding two (read_ v)
  change increment _ (u+d)=_ at U
  change increment _ (v+d)=_ at V
  rw [up,left,symb] at U;rw [down,right,symb] at V
  have lastU:bit x (u+d)=false:=by cases eq:bit x (u+d) <;> simp_all
  have lastV:bit x (v+d)=true:=by cases eq:bit x (v+d) <;> simp_all
  have order:block (bit x) u (d+1)<block (bit x) v (d+1):=by rw [block.eq_2,block.eq_2,common,lastU,lastV];simp
  rw [←suffix_shift xp,←suffix_shift xp] at order
  by_contra! rev
  have wrong:address (suffixValue x v) (d+1)≤address (suffixValue x u) (d+1):=
    Nat.floor_mono (mul_le_mul_of_nonneg_left rev (by positivity))
  omega

theorem forbidden_first_last {x:ℝ} (xp:0≤x) {k a:ℤ} {m L:ℕ} (kp:0<k) (kl:k<(L:ℤ)) (det:k*(m:ℤ)+1=a*(L:ℤ))
    {H:ℕ→ℤ} (read_:∀b t:ℕ,t<L → profile k L (H b) t=subcounts (zeroPrefix (bit x)) b t)
    (i j:ℕ):
    (suffixValue x i ≤ suffixValue x j → ¬(H i=k-1 ∧ H j=k)) ∧
    (suffixValue x j ≤ suffixValue x i → ¬(H i=k ∧ H j=k-1)):=by
  constructor
  · rintro le ⟨l,r⟩
    exact (not_lt_of_ge le) (suffix_label_order xp kp kl det read_ r l)
  · rintro le ⟨l,r⟩
    exact (not_lt_of_ge le) (suffix_label_order xp kp kl det read_ l r)

#print axioms suffix_label_order
#print axioms forbidden_first_last
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

