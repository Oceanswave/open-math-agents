import FirstEmptyCentralRays
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth

theorem dyadic_gap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {m i:ℕ} (fit:i+1<2^m) (nz:rayDet m (i+1)≠0):
    let z:ℝ:=(i+1:ℕ)/2^m;let stops:=rayStops m i
    ∀x∈Icc (z-1/2^(m+stops.1)) (z+1/2^(m+stops.2)),f x≠x:=by
  let j:=i+1;let z:ℝ:=(j:ℝ)/2^m
  let L:=(rayStops m i).1;let R:=(rayStops m i).2
  dsimp only
  intro x mem fixed
  have lp (k:ℕ):0<2^k*j:=Nat.mul_pos (Nat.two_pow_pos _) (by dsimp [j];omega)
  have size (k:ℕ):2^k*j<2^(m+k):=by rw [pow_add,mul_comm (2^m)];exact Nat.mul_lt_mul_of_pos_left fit (Nat.two_pow_pos _)
  have center (k:ℕ):((2^k*j:ℕ):ℝ)/2^(m+k)=z:=by dsimp [z];push_cast;rw [pow_add];field_simp
  have elim (k t:ℕ) (bound:t<2^(m+k)) (dy:x∈meshInterval (m+k) t) (empty:¬(fineOverlap (m+k) t).Nonempty):False:=by
    have h:x∈Icc (0:ℝ) 1:=⟨(by positivity : 0≤(t:ℝ)/2^(m+k)).trans dy.1,dy.2.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast bound : (t:ℝ)+1≤2^(m+k)))⟩
    exact empty ⟨x,(graph_cell hf bound h).mpr ⟨dy,by rwa [fixed]⟩⟩
  by_cases le:x≤z
  · have none:=((first_empty_rays fit nz L).1.not).mpr (lt_irrefl L)
    apply elim L (2^L*j-1) (by have g:=size L;omega) _ none
    change ((2^L*j-1:ℕ):ℝ)/2^(m+L)≤x ∧ x≤(((2^L*j-1:ℕ):ℝ)+1)/2^(m+L)
    rw [Nat.cast_sub (lp L),Nat.cast_one,sub_add_cancel,sub_div,center]
    exact ⟨mem.1,le⟩
  · have none:=((first_empty_rays fit nz R).2.not).mpr (lt_irrefl R)
    apply elim R (2^R*j) (size R) _ none
    change ((2^R*j:ℕ):ℝ)/2^(m+R)≤x ∧ x≤(((2^R*j:ℕ):ℝ)+1)/2^(m+R)
    rw [add_div,center]
    exact ⟨le_of_not_ge le,mem.2⟩

def rayQuick (n i:ℕ):Bool:=
  let m:=n+1;let s:=mesh n i;let stops:=rayStops m (2*i);let z:=middleQ s
  decide (z-1/(2:ℚ)^(m+stops.1)≤lowerQ s ∨ upperQ s≤z+1/(2:ℚ)^(m+stops.2))

theorem quick_four:(rayQuick 9 215 && rayQuick 10 430 && rayQuick 14 6887 && rayQuick 16 27549)=true ∧ rayQuick 5 13=false:=by decide +kernel

theorem candidate_free_half {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (c:splitCandidate n i) (pass:rayQuick n i=true):
    let s:=mesh n i;let z:ℝ:=middleQ s
    (∀x∈Icc ((lowerQ s:ℚ):ℝ) z,f x≠x) ∨ (∀x∈Icc z ((upperQ s:ℚ):ℝ),f x≠x):=by
  let m:=n+1;let s:=mesh n i
  let z:ℝ:=middleQ s
  let zQ:=middleQ s
  let L:=(rayStops m (2*i)).1;let R:=(rayStops m (2*i)).2
  have fit:2*i+1<2^(n+1):=by have b:=c.1;rw [pow_succ];omega
  have F:=dyadic_gap hf fit (candidate_ray_nonzero c)
  dsimp only at F
  have Z:(((2*i+1:ℕ):ℝ)/2^(n+1))=z:=by dsimp [z,s,middleQ,mesh];push_cast;rw [pow_succ];ring
  rw [Z] at F
  change decide (zQ-1/(2:ℚ)^(m+L)≤lowerQ s ∨ upperQ s≤zQ+1/(2:ℚ)^(m+R))=true at pass
  rw [decide_eq_true_eq] at pass
  rcases pass with A|B
  · left
    have lo:z-1/(2:ℝ)^(m+L)≤(lowerQ s:ℝ):=by
      have H:(((zQ-1/(2:ℚ)^(m+L)):ℚ):ℝ)≤(lowerQ s:ℝ):=Rat.cast_le.mpr A
      push_cast at H;exact H
    intro x mem
    exact F x ⟨lo.trans mem.1,mem.2.trans (by apply le_add_of_nonneg_right;positivity)⟩
  · right
    have hi:(upperQ s:ℝ)≤z+1/(2:ℝ)^(m+R):=by
      have H:(upperQ s:ℝ)≤(((zQ+1/(2:ℚ)^(m+R)):ℚ):ℝ):=Rat.cast_le.mpr B
      push_cast at H;exact H
    intro x mem
    exact F x ⟨(by apply sub_le_self;positivity : z-1/2^(m+L)≤z).trans mem.1,mem.2.trans hi⟩
#print axioms dyadic_gap
#print axioms quick_four
#print axioms candidate_free_half
end MinkowskiSeparation.LevelTest

