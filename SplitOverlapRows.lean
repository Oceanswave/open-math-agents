import PairedRowOverlap
open private MinkowskiSeparation.LevelTest.unit_bounds from SplitChainCertificate
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth

def intersectsQ (s:Box) (a b:ℚ):Bool:=
  decide (max a (max ((s.j:ℚ)/s.m) ((s.a:ℚ)/s.b)) ≤ min b (min (((s.j:ℚ)+1)/s.m) ((s.c:ℚ)/s.d)))

theorem intersects_correct (h j:ℕ) (a b:ℚ):
    intersectsQ (mesh h j) a b=true ↔ (Icc (a:ℝ) b ∩ fineOverlap h j).Nonempty:=by
  let lower:=max a (max ((j:ℚ)/2^h) (pointQ h j))
  let upper:=min b (min (((j:ℚ)+1)/2^h) (pointQ h (j+1)))
  have rat:intersectsQ (mesh h j) a b=true ↔ lower≤upper:=by
    simp only [intersectsQ,mesh,pointQ,lower,upper,Nat.cast_pow,Nat.cast_ofNat,decide_eq_true_eq]
  rw [rat,←Rat.cast_le (K:=ℝ)]
  dsimp [lower,upper,pointQ]
  push_cast
  unfold fineOverlap meshInterval point
  constructor
  · intro cmp
    refine ⟨max (a:ℝ) (max ((j:ℝ)/2^h) (((vertex h j).1:ℝ)/(vertex h j).2)),?_,?_,?_⟩
    all_goals simp only [mem_Icc,le_min_iff,max_le_iff] at *;grind
  · rintro ⟨t,⟨ta,tb⟩,⟨t1,t2⟩,⟨t3,t4⟩⟩
    apply (max_le ta (max_le t1 t3)).trans (le_min tb (le_min t2 t4))

def overlapsAt (h:ℕ) (a b:ℚ):Bool:= (List.range (2^h)).any fun j=>intersectsQ (mesh h j) a b

theorem miss_iff_overlap {a b:ℚ} (A:a∈Icc (0:ℚ) 1) (B:b∈Icc (0:ℚ) 1) (h:ℕ):
    (fastSweep true h b a=false ∧ fastSweep false h a b=false) ↔ overlapsAt h a b=true:=by
  rw [paired_failure A B]
  simp only [overlapsAt,List.any_eq_true,List.mem_range,intersects_correct]

theorem midpoint_unit {n i:ℕ} (fit:i<2^n):middleQ (mesh n i)∈Icc (0:ℚ) 1:=by
  have P:0<(2*2^n:ℕ):=Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  change 0≤((2*i+1:ℕ):ℚ)/(2*2^n:ℕ) ∧ ((2*i+1:ℕ):ℚ)/(2*2^n:ℕ)≤1
  exact ⟨by positivity,(div_le_one (by exact_mod_cast P)).mpr (by exact_mod_cast (show 2*i+1≤2*2^n by omega))⟩

theorem failed_split_iff {n i:ℕ} (fit:i<2^n) (h:ℕ):
    let s:=mesh n i;let z:=middleQ s
    fastSplit s h=false ↔ overlapsAt h (lowerQ s) z=true ∧ overlapsAt h z (upperQ s)=true:=by
  dsimp only
  obtain ⟨L,U⟩:=MinkowskiSeparation.LevelTest.unit_bounds fit MinkowskiConstruction.exists_question
  have Z:=midpoint_unit fit
  rw [←miss_iff_overlap L Z,←miss_iff_overlap Z U]
  simp only [fastSplit,middleQ,Bool.or_eq_false_iff]
  tauto

theorem five_iff_empty_half:(type_of% @OMA.S_oeis_a048820.main) ↔ ∀n i:ℕ,splitCandidate n i →
    ∃d:ℕ,let s:=mesh n i;let z:=middleQ s;let h:=n+(d+1)
          overlapsAt h (lowerQ s) z=false ∨ overlapsAt h z (upperQ s)=false:=by
  rw [split_relative_criterion]
  apply forall_congr';intro n;apply forall_congr';intro i;apply forall_congr';intro cand
  apply exists_congr;intro d
  have e:=failed_split_iff cand.1 (n+(d+1))
  dsimp only at e ⊢
  grind
#print axioms intersects_correct
#print axioms failed_split_iff
#print axioms five_iff_empty_half
end MinkowskiSeparation.LevelTest
