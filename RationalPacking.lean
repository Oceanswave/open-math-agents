import Mathlib
namespace MinkowskiProjective.Packing

theorem separation {x y:ℚ} {L:ℕ} (lt:x<y) (bound:x.den*y.den≤L) :
    1 ≤ (L:ℝ)*((y:ℝ)-x) := by
  have posx:0<(x.den:ℝ):=by exact_mod_cast x.den_pos
  have posy:0<(y.den:ℝ):=by exact_mod_cast y.den_pos
  have lx:(x:ℝ)*x.den=x.num:=by rw [Rat.cast_def];field_simp
  have ly:(y:ℝ)*y.den=y.num:=by rw [Rat.cast_def];field_simp
  have ltR:(x:ℝ)<(y:ℝ):=by exact_mod_cast lt
  have cross:(x.num:ℝ)*y.den<(y.num:ℝ)*x.den:=by
    rw [Rat.cast_def,Rat.cast_def] at ltR
    exact (div_lt_div_iff₀ posx posy).mp ltR
  have crossI:x.num*(y.den:ℤ)<y.num*(x.den:ℤ):=by exact_mod_cast cross
  have unit:x.num*(y.den:ℤ)+1≤y.num*(x.den:ℤ):=by omega
  have unitR:(x.num:ℝ)*y.den+1≤(y.num:ℝ)*x.den:=by exact_mod_cast unit
  have first:1≤((x.den:ℝ)*y.den)*((y:ℝ)-x):=by
    nlinarith only [unitR,congrArg (fun z:ℝ=>z*y.den) lx,congrArg (fun z:ℝ=>z*x.den) ly]
  apply first.trans (mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ltR.le))
  exact_mod_cast bound

noncomputable def slot (L:ℕ) (x:ℚ):ℕ:=⌊(L:ℝ)*(x:ℝ)⌋₊

theorem strictly_ordered {x y:ℚ} {L:ℕ} (hx:0≤x) (lt:x<y) (bound:x.den*y.den≤L) :
    slot L x < slot L y:=by
  have sep:=separation lt bound
  have pos:(0:ℝ)≤x:=by exact_mod_cast hx
  have lo:(slot L x:ℝ)≤L*(x:ℝ):=Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) pos)
  have hi:(L:ℝ)*(y:ℝ)<slot L y+1:=Nat.lt_floor_add_one _
  by_contra! bad
  have z:(slot L y:ℝ)≤ slot L x:=by exact_mod_cast bad
  linarith only [sep,lo,hi,z]

theorem image_card {S:Finset ℚ} {H L:ℕ} (size:H*H≤L)
    (good:∀ x∈S,0≤x ∧ x.den≤H) : (S.image (slot L)).card=S.card:=by
  apply Finset.card_image_of_injOn
  intro x hx y hy eq
  obtain ⟨px,bx⟩:=good x hx
  obtain ⟨py,by'⟩:=good y hy
  rcases lt_trichotomy x y with lt|same|gt
  · exact (strictly_ordered px lt ((Nat.mul_le_mul bx by').trans size)).ne.elim eq
  · exact same
  · exact (strictly_ordered py gt ((Nat.mul_le_mul by' bx).trans size)).ne.elim eq.symm
#print axioms image_card
end MinkowskiProjective.Packing

