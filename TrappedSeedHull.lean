import EscapeFromDriftInterval
open private MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs from OrbitBracket
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

structure LowerExtrema (f:ℝ→ℝ) (l u:ℝ):Prop where
  lseed:l∈Ioo (5/12:ℝ) (3/7)
  useed:u∈Ioo (5/12:ℝ) (3/7)
  leftFix:f l=l
  rightFix:f u=u
  leftSign:LeftOuter f l
  rightSign:RightOuter f u
  bound:∀ t∈Icc (5/12:ℝ) (3/7),f t=t → l≤t ∧ t≤u

theorem lower_extrema_exist {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):∃ l u:ℝ,LowerExtrema f l u:=by
  obtain ⟨l,u,a,b,c,d,e,g,h⟩:=extremal_outer hf
  exact ⟨l,u,a,b,c,d,e,g,h⟩

theorem unit_iterate {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Icc (0:ℝ) 1) (n:ℕ):
    (f^[n]) x∈Icc (0:ℝ) 1:=by
  induction n with
  | zero=>exact hx
  | succ n ih=>
    rw [Function.iterate_succ_apply']
    have a:=Orbit.increasing hf (show (0:ℝ)∈Icc 0 1 by norm_num) ih ih.1
    have b:=Orbit.increasing hf ih (show (1:ℝ)∈Icc 0 1 by norm_num) ih.2
    rw [hf.2.1] at a;rw [hf.2.2.1] at b
    exact ⟨a,b⟩

theorem ordered_iterate {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (hx:x∈Icc (0:ℝ) 1) (hy:y∈Icc (0:ℝ) 1) (xy:x≤y) (n:ℕ):(f^[n]) x≤(f^[n]) y:=by
  induction n with
  | zero=>exact xy
  | succ n ih=>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact Orbit.increasing hf (unit_iterate hf hx _) (unit_iterate hf hy _) ih

theorem fixed_iterate {f:ℝ→ℝ} {x:ℝ} (fx:f x=x) (n:ℕ):(f^[n]) x=x:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Function.iterate_succ_apply',ih,fx]

theorem seed_escape_sides {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {l u:ℝ} (H:LowerExtrema f l u)
    {x:ℝ} (seed:x∈Icc (5/12:ℝ) (3/7)):
    (x<l ↔ ∃ n:ℕ,(f^[n]) x<5/12) ∧ (u<x ↔ ∃ n:ℕ,3/7<(f^[n]) x):=by
  have unit {v:ℝ} (h:v∈Icc (5/12:ℝ) (3/7)):v∈Icc (0:ℝ) 1:=⟨by linarith [h.1],by linarith [h.2]⟩
  have E:=MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf
  constructor
  · constructor
    · intro lo
      apply finite_escape_left seed.1 (hf.1.mono (fun t ht=>unit ⟨ht.1,ht.2.trans seed.2⟩))
      intro t h
      rcases h.1.eq_or_lt with eq|lt
      · rw [←eq];exact E.1
      · exact H.leftSign t ⟨lt,h.2.trans_lt lo⟩
    · rintro ⟨n,exit_⟩
      by_contra! le
      have b:=ordered_iterate hf (unit ⟨H.lseed.1.le,H.lseed.2.le⟩) (unit seed) le n
      rw [fixed_iterate H.leftFix] at b
      linarith only [H.lseed.1,b,exit_]
  · constructor
    · intro hi
      apply finite_escape_right seed.2 (hf.1.mono (fun t ht=>unit ⟨seed.1.trans ht.1,ht.2⟩))
      intro t h
      rcases h.2.eq_or_lt with eq|lt
      · rw [eq];exact E.2
      · exact H.rightSign t ⟨hi.trans_le h.1,lt⟩
    · rintro ⟨n,exit_⟩
      by_contra! le
      have b:=ordered_iterate hf (unit seed) (unit ⟨H.useed.1.le,H.useed.2.le⟩) le n
      rw [fixed_iterate H.rightFix] at b
      linarith only [H.useed.2,b,exit_]

theorem trapped_iff_hull {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {l u:ℝ} (H:LowerExtrema f l u)
    {x:ℝ} (seed:x∈Icc (5/12:ℝ) (3/7)):
    (∀ n:ℕ,(f^[n]) x∈Icc (5/12:ℝ) (3/7)) ↔ x∈Icc l u:=by
  obtain ⟨left,right⟩:=seed_escape_sides hf H seed
  constructor
  · intro stay
    exact ⟨le_of_not_gt (fun lo=>by obtain ⟨n,lt⟩:=left.mp lo;exact (not_lt_of_ge (stay n).1) lt),
      le_of_not_gt (fun hi=>by obtain ⟨n,lt⟩:=right.mp hi;exact (not_lt_of_ge (stay n).2) lt)⟩
  · intro h n
    exact ⟨le_of_not_gt (fun lt=>(not_lt_of_ge h.1) (left.mpr ⟨n,lt⟩)),
      le_of_not_gt (fun lt=>(not_lt_of_ge h.2) (right.mpr ⟨n,lt⟩))⟩

#print axioms lower_extrema_exist
#print axioms seed_escape_sides
#print axioms trapped_iff_hull
end MinkowskiSeparation.MixedGrowth.Chords

