import SupportedPeriodicExclusion
import Mathlib.Data.Fintype.Pigeonhole
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set

theorem suffix_compose {y : ℝ} (yp : 0 ≤ y) (m t : ℕ) :
    suffixValue (suffixValue y m) t=suffixValue y (m+t) := by
  unfold suffixValue
  change (2:ℝ)^t*((2:ℝ)^m*y-address y m)-address (suffixValue y m) t=_
  rw [suffix_shift yp,block_address yp,pow_add]
  push_cast
  ring

theorem rational_suffix_collision (r : ℚ) (rp : 0 ≤ (r:ℝ)) :
    ∃ m t : ℕ,0 < t ∧ suffixValue (r:ℝ) (m+t)=suffixValue (r:ℝ) m := by
  let q:=r.den
  let num (n : ℕ) : ℤ:=(2:ℤ)^n*r.num-(q:ℤ)*address (r:ℝ) n
  have qr:0 < (q:ℝ):=by exact_mod_cast r.pos
  have prod (n : ℕ) : (q:ℝ)*suffixValue (r:ℝ) n=(num n:ℝ) := by
    have e:(q:ℝ)*(r:ℝ)=r.num:=by rw [Rat.cast_def];change (q:ℝ)*(_/q)=_;field_simp
    dsimp [num,suffixValue]
    push_cast
    linear_combination (2:ℝ)^n*e
  have lim (n : ℕ) : 0 ≤ num n ∧ num n < q := by
    obtain ⟨lo,hi⟩:=cell_address rp n
    have a:0 ≤ suffixValue (r:ℝ) n:=sub_nonneg.mpr lo
    have b:suffixValue (r:ℝ) n < 1:=by unfold suffixValue;linarith only [hi]
    have l:=mul_nonneg qr.le a
    have h:=mul_lt_mul_of_pos_left b qr
    rw [prod] at l
    rw [prod,mul_one] at h
    exact ⟨by exact_mod_cast l,by exact_mod_cast h⟩
  let index (n : ℕ) : Fin q:=⟨(num n).toNat,by have h:=lim n;omega⟩
  obtain ⟨i,j,diff,same⟩:=Finite.exists_ne_map_eq_of_infinite index
  have ij:=congrArg Fin.val same
  change (num i).toNat=(num j).toNat at ij
  have nEq:num i=num j:=by have h:=lim i;have k:=lim j;omega
  have val:suffixValue (r:ℝ) i=suffixValue (r:ℝ) j:=
    (mul_right_inj' qr.ne').mp ((prod i).trans ((congrArg (fun n:ℤ=>(n:ℝ)) nEq).trans (prod j).symm))
  rcases lt_or_gt_of_ne diff with l|g
  · exact ⟨i,j-i,by omega,by rwa [show i+(j-i)=j by omega,eq_comm]⟩
  · exact ⟨j,i-j,by omega,by rwa [show j+(i-j)=i by omega]⟩

theorem irrational_nondyadic_support {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {z P : ℝ}
    (zp : 0 < z) (pp : 0 < P) (line : Supports (ordinate f) z P) (nd : Nondyadic (ordinate f z)) :
    Irrational (ordinate f z) := by
  rintro ⟨r,e⟩
  have y0:0 ≤ ordinate f z:=(supported_ordinate_bounds hf zp.le nd).1
  obtain ⟨m,t,tp,eq⟩:=rational_suffix_collision r (e ▸ y0)
  rw [e] at eq
  obtain ⟨u,L,up,lp,next,ev⟩:=upper_support_suffix hf zp pp line nd m
  have cyc : suffixValue (ordinate f u) t=ordinate f u:=by rw [ev,suffix_compose y0,eq]
  exact no_pure_periodic_support hf up lp next (ev ▸ suffix_nondyadic nd m) tp cyc

#print axioms rational_suffix_collision
#print axioms irrational_nondyadic_support
end MinkowskiSeparation.MixedGrowth.Chords

