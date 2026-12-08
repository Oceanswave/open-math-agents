import OMAReductions.R_oeis_a048820_R1_H3_R18_H1_R1_H1_R1
/-! Integer orbits, fixed-point extrema, and eventual escape from the seed interval. Credit: @Oceanswave. -/
namespace MinkowskiSeparation.CenterGrowth
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.Bisection
end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.MixedGrowth
end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.RunGrowth
end MinkowskiSeparation.RunGrowth
namespace MinkowskiSeparation.Jump
end MinkowskiSeparation.Jump
namespace MinkowskiSeparation.MixedGrowth.Chords
end MinkowskiSeparation.MixedGrowth.Chords
namespace MinkowskiConstruction
end MinkowskiConstruction
namespace CapturedTuple
end CapturedTuple
namespace MinkowskiSeparation.Strong
end MinkowskiSeparation.Strong
namespace MinkowskiLocalSlopes.Mesh.Blocks
end MinkowskiLocalSlopes.Mesh.Blocks
namespace MinkowskiLocalSlopes.Mesh
end MinkowskiLocalSlopes.Mesh
namespace MinkowskiLocalSlopes.Mesh.Orbit
end MinkowskiLocalSlopes.Mesh.Orbit

-- RationalOrbit
open private OMA.R_oeis_a048820_R1.right_branch from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
/-- Integer numerator and binary denominator exponent of the image of p/q. -/
def question (p q : ℕ) : ℕ×ℕ :=
  if p=0 then (0,0) else if q≤p then (1,0) else if 2*p≤q then
    let d:=question p (q-p)
    (d.1,d.2+1)
  else
    let d:=question (2*p-q) p
    (2^d.2+d.1,d.2+1)
termination_by q
decreasing_by all_goals omega
noncomputable def dyad (v : ℕ×ℕ) : ℝ := (v.1:ℝ)/2^v.2
theorem question_eq {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) (p q : ℕ) (qp : 0<q) (le : p≤q) :
    f ((p:ℝ)/q)=dyad (question p q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih=>
    rw [question]
    split
    · rename_i z;subst p
      simp [dyad,hf.2.1]
    split
    · rename_i l
      have e : p=q := by omega
      subst p
      simp [dyad,Nat.ne_of_gt qp,hf.2.2.1]
    rename_i pq
    have ppos : 0<p := by omega
    have pR : (0:ℝ)<p := by exact_mod_cast ppos
    have qR : (0:ℝ)<q := by exact_mod_cast qp
    split
    · rename_i lower
      have less : q-p<q := by omega
      have pos : 0<q-p := by omega
      have cast : ((q-p:ℕ):ℝ)=(q:ℝ)-p := Nat.cast_sub le
      have pqr : (0:ℝ)<q-p := sub_pos.mpr (by exact_mod_cast (show p<q by omega))
      let v:=(p:ℝ)/(q-p:ℕ)
      have in_ : v∈Icc (0:ℝ) 1 := ⟨by dsimp [v];positivity,(div_le_one (by exact_mod_cast pos)).mpr (by exact_mod_cast (show p≤q-p by omega))⟩
      have domain : v/(1+v)=(p:ℝ)/q := by
        dsimp [v];rw [cast];field_simp [pqr.ne'];ring
      have left:=hf.2.2.2.2 v in_
      rw [domain] at left
      have u:=ih (q-p) less p pos (by omega)
      change f v=_ at u
      rw [left,u]
      dsimp [dyad]
      rw [pow_succ,div_div]
    · have other : 2*p-q≤p := by omega
      have fit : q≤2*p := by omega
      let v:=((2*p-q:ℕ):ℝ)/p
      have in_ : v∈Icc (0:ℝ) 1 := ⟨by dsimp [v];positivity,(div_le_one pR).mpr (by exact_mod_cast other)⟩
      have domain : 1/(2-v)=(p:ℝ)/q := by
        dsimp [v];rw [Nat.cast_sub fit,Nat.cast_mul,Nat.cast_ofNat]
        field_simp [pR.ne',qR.ne'] <;> ring <;> simp [qR.ne']
      have right:=(OMA.R_oeis_a048820_R1.right_branch hf in_).2
      rw [domain] at right
      have u:=ih p (by omega) _ ppos other
      change f v=_ at u
      rw [right,u]
      dsimp [dyad];push_cast
      rw [pow_succ]
      field_simp
def nextDyad (v : ℕ×ℕ) := question v.1 (2^v.2)
theorem next_eq {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) (v : ℕ×ℕ) (inside_ : v.1≤2^v.2) :
    f (dyad v)=dyad (nextDyad v) := by
  simpa only [dyad,nextDyad,Nat.cast_pow,Nat.cast_ofNat] using question_eq hf v.1 (2^v.2) (by positivity) inside_
theorem bounded_code (p q : ℕ) : (question p q).1≤2^(question p q).2 := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih=>
    rw [question]
    split <;> try decide
    split <;> try decide
    split
    · have v:=ih (q-p) (by omega) p
      dsimp only;rw [pow_succ];omega
    · have v:=ih p (by omega) (2*p-q)
      dsimp only;rw [pow_succ];omega
end MinkowskiLocalSlopes.Mesh.Orbit

-- EffectiveExceptionalPoints
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Filter
open scoped Topology
def orbitCode (p q n:ℕ):ℕ×ℕ:=(Orbit.nextDyad^[n]) (Orbit.question p q)
def orbitRational (p q n:ℕ):ℚ:=let v:=orbitCode p q n;(v.1:ℚ)/2^v.2
theorem rational_iterate {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q:ℕ}
    (qp:0 < q) (le:p ≤ q) (n:ℕ):((orbitRational p q n:ℚ):ℝ)=(f^[n+1]) ((p:ℝ)/q):=by
  have bounds (k:ℕ):(orbitCode p q k).1 ≤ 2^(orbitCode p q k).2:=by
    cases k with
    | zero=>exact Orbit.bounded_code p q
    | succ n=>simpa only [orbitCode,Function.iterate_succ_apply',Orbit.nextDyad] using
        (Orbit.bounded_code (orbitCode p q n).1 (2^(orbitCode p q n).2))
  have cast_ (k:ℕ):((orbitRational p q k:ℚ):ℝ)=Orbit.dyad (orbitCode p q k):=by
    simp [orbitRational,Orbit.dyad]
  rw [cast_]
  induction n with
  | zero=>exact (Orbit.question_eq hf p q qp le).symm
  | succ n ih=>
    rw [Function.iterate_succ_apply',←ih,Orbit.next_eq hf _ (bounds n)]
    simp only [orbitCode,Function.iterate_succ_apply']
end MinkowskiSeparation.MixedGrowth

-- RationalSeedEscapes
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
theorem typed_seed_orbit {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {y:ℚ}
    (hy:y∈Icc (5/12:ℚ) (3/7)) (n:ℕ):
    ((orbitRational y.num.toNat y.den n:ℚ):ℝ)=(f^[n+1]) (y:ℝ):=by
  have yp:0≤y:=le_trans (by norm_num) hy.1
  have castnum:((y.num.toNat:ℕ):ℝ)=(y.num:ℝ):=by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr yp)
  have idy:(y:ℝ)=(y.num.toNat:ℝ)/y.den:=by rw [castnum,Rat.cast_def]
  have le:y.num.toNat≤y.den:=by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply (div_le_one (by exact_mod_cast y.den_pos : (0:ℝ)<y.den)).mp
    rw [←idy]
    have yr:y≤1:=le_trans hy.2 (by norm_num)
    exact_mod_cast yr
  rw [idy]
  exact rational_iterate hf y.den_pos le n
end MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R18_H1_R1_H1_R1.H2 := by
  intro f hf
  refine ⟨MinkowskiLocalSlopes.Mesh.Orbit.question,?_,?_⟩
  · intro p q; rw [MinkowskiLocalSlopes.Mesh.Orbit.question]
  · intro y hy n; exact typed_seed_orbit hf hy n
