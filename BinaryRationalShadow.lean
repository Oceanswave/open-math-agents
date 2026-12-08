import ExtremalPrefixDecision
import ReversedRationalInterior
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection Chords Chords.BirthFan

theorem bounded_fibonacci_age {b D:ℕ} (big:12≤D) (bp:0<b) (small:b<2^D):
    fibonacciAge b≤ageFromBits D:=by
  have log_:=Nat.log_lt_of_lt_pow bp.ne' small
  have m:massBits b≤D:=by
    by_cases h:6≤Nat.log 2 b
    · have t:=logarithmic_mass_bound h;omega
    · unfold massBits;omega
  have l:=Nat.log_mono_right (b:=2) (Nat.add_le_add_right m 4)
  unfold fibonacciAge ageFromBits
  omega

theorem coarse_separation {x:ℝ} (sep:Separated x) {p q D:ℕ} (qp:0<q) (big:12≤D)
    (small:q<2^D) (seed:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7)):
    1≤((ageFromBits D:ℝ)+4)*(q:ℝ)^2*|x-(p:ℝ)/q|:=by
  let g:=p.gcd q
  let a:=p/g
  let b:=q/g
  have gp:0<g:=Nat.gcd_pos_of_pos_right p qp
  have pe:a*g=p:=Nat.div_mul_cancel (Nat.gcd_dvd_left p q)
  have qe:b*g=q:=Nat.div_mul_cancel (Nat.gcd_dvd_right p q)
  have bp:0<b:=by
    apply Nat.pos_of_ne_zero
    intro h
    exact qp.ne' (qe.symm.trans (by rw [h,zero_mul]))
  have bq:b≤q:=qe ▸ Nat.le_mul_of_pos_right b gp
  have same:(p:ℝ)/q=(a:ℝ)/b:=by
    rw [←pe,←qe];push_cast
    have G:0<(g:ℝ):=by exact_mod_cast gp
    have B:0<(b:ℝ):=by exact_mod_cast bp
    field_simp
  rw [same] at seed ⊢
  have B:0<(b:ℝ):=by exact_mod_cast bp
  have ap:0<a:=by exact_mod_cast (div_pos_iff_of_pos_right B).mp (show 0<(a:ℝ)/b by linarith [seed.1])
  have ab:a<b:=by exact_mod_cast (div_lt_one B).mp (show (a:ℝ)/b<1 by linarith [seed.2])
  have gap:=sep a b ap ab (Nat.coprime_div_gcd_div_gcd gp) seed
  have ag:(fibonacciAge b:ℝ)≤ageFromBits D:=by exact_mod_cast bounded_fibonacci_age big bp (bq.trans_lt small)
  have bs:(b:ℝ)^2≤(q:ℝ)^2:=by exact_mod_cast Nat.pow_le_pow_left bq 2
  exact gap.trans (mul_le_mul_of_nonneg_right (mul_le_mul (show (fibonacciAge b:ℝ)+4≤(ageFromBits D:ℝ)+4 by linarith only [ag]) bs (by positivity) (by positivity)) (abs_nonneg _))

theorem shadow_of_separated {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (sep:Separated x)
    {p q N D:ℕ} (qp:0<q) (large:16≤N) (big:12≤D) (small:q<2^D)
    (lo:address x N*q≤2^N*p) (hi:2^N*p≤(address x N+1)*q):
    2^N≤(ageFromBits D+4)*q^2:=by
  let j:=address x N
  let r:ℝ:=(p:ℝ)/q
  have Q:0<(q:ℝ):=by exact_mod_cast qp
  have M:0<(2:ℝ)^N:=by positivity
  have A:(j:ℝ)≤2^N*r:=by
    have eq:((2:ℝ)^N*r)*q=2^N*p:=by dsimp[r];field_simp
    apply le_of_mul_le_mul_right _ Q
    rw [eq];exact_mod_cast lo
  have B:(2:ℝ)^N*r≤(j:ℝ)+1:=by
    have eq:((2:ℝ)^N*r)*q=2^N*p:=by dsimp[r];field_simp
    apply le_of_mul_le_mul_right _ Q
    rw [eq];exact_mod_cast hi
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  obtain ⟨_,_,low,up⟩:=outer_indices hf half fx large
  change (5/12:ℝ)<((j:ℝ)-1)/2^N at low
  change ((j:ℝ)+2)/2^N<(3/7:ℝ) at up
  have seed:r∈Ioo (5/12:ℝ) (3/7):=by
    constructor
    · apply lt_of_mul_lt_mul_left (a:=(2:ℝ)^N) _ M.le
      linarith only [(lt_div_iff₀ M).mp low,A,mul_comm ((5:ℝ)/12) ((2:ℝ)^N)]
    · apply lt_of_mul_lt_mul_left (a:=(2:ℝ)^N) _ M.le
      linarith only [(div_lt_iff₀ M).mp up,B,mul_comm ((3:ℝ)/7) ((2:ℝ)^N)]
  obtain ⟨L,U⟩:=cell_address half.1.le N
  change (j:ℝ)≤2^N*x at L
  change (2:ℝ)^N*x<(j:ℝ)+1 at U
  have err:(2:ℝ)^N*|x-r|≤1:=by
    rw [←abs_of_nonneg M.le,←abs_mul,mul_sub]
    exact abs_le.mpr ⟨by linarith only [B,L],by linarith only [A,U]⟩
  have gap:=coarse_separation sep qp big small seed
  change 1≤((ageFromBits D:ℝ)+4)*(q:ℝ)^2*|x-r| at gap
  have E:=mul_le_mul_of_nonneg_left err (show 0≤((ageFromBits D:ℝ)+4)*(q:ℝ)^2 by positivity)
  have F:=mul_le_mul_of_nonneg_left gap M.le
  exact_mod_cast (by nlinarith only [E,F] : (2:ℝ)^N≤((ageFromBits D:ℝ)+4)*(q:ℝ)^2)
theorem address_rational_shadow {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (side:LeftOuter f x ∨ RightOuter f x)
    {p q N D:ℕ} (qp:0<q) (large:16≤N) (big:12≤D) (small:q<2^D)
    (lo:address x N*q≤2^N*p) (hi:2^N*p≤(address x N+1)*q):
    2^N≤(ageFromBits D+4)*q^2:=
  shadow_of_separated hf win fx (separated_on_side hf win fx side) qp large big small lo hi
#print axioms coarse_separation
#print axioms address_rational_shadow
end MinkowskiSeparation.MixedGrowth

