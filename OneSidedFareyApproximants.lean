import DescendingDiophantineBounds
import FixedContactParameters
import QuestionImageHeight
open private MinkowskiSeparation.MixedGrowth.near_edge from DyadicMixing
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem nondyadic_late_bit {x:ℝ} (xp:0≤x) (nd:Nondyadic x) (N:ℕ) (dir:Bool):
    ∃ k≥N,bit x k=dir := by
  by_contra! absent
  let side:=!dir
  let j:=sideIndex (address x N) side
  let δ:=|x-(j:ℝ)/2^N|
  have pos:0<δ:=abs_pos.mpr (sub_ne_zero.mpr (nd N j))
  obtain ⟨k,large⟩:=pow_unbounded_of_one_lt (1/δ) (by norm_num : (1:ℝ)<2)
  have same (a:ℕ) : bit x (N+a)=side:=by
    have no:=absent (N+a) (by omega)
    cases dir <;> simpa [side] using no
  have eq:=constant_word xp side N k (fun a _=>same a)
  have near:=MinkowskiSeparation.MixedGrowth.near_edge xp (N+k) side
  rw [eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add] at near
  change |x-(2^k*(j:ℝ))/((2:ℝ)^N*2^k)|≤_ at near
  have cancel:(2:ℝ)^k*j/(2^N*2^k)=j/(2:ℝ)^N:=by field_simp
  rw [cancel] at near
  change δ≤_ at near
  have A:1<(2:ℝ)^k*δ:=(div_lt_iff₀ pos).mp large
  have B:= (le_div_iff₀ (show 0<(2:ℝ)^N*2^k by positivity)).mp near
  have power:1≤(2:ℝ)^N:=one_le_pow₀ (by norm_num)
  nlinarith only [A,B,mul_nonneg (sub_nonneg.mpr power) (mul_pos (show 0<(2:ℝ)^k by positivity) pos).le]

theorem eventual_height_of_late_bits (s:ℕ→Bool) (late:∀ N dir,∃ k≥N,s k=dir) (Q:ℕ):
    ∃ N:ℕ,∀ k≥N,Q < height s k:=by
  let a:=2*(Q+1)
  obtain ⟨i,ai,l⟩:=late a false
  obtain ⟨j,aj,r⟩:=late a true
  let N:=max i j+1
  have both:Mixed s a N:=by
    intro dir;cases dir
    · exact ⟨i,ai,by dsimp[N];omega,l⟩
    · exact ⟨j,aj,by dsimp[N];omega,r⟩
  have sum:=sum_growth s 0 a
  simp only [Nat.zero_add,show height s 0=1 by rfl,show pair s 0=(1,1) by rfl,Nat.mul_one] at sum
  have H:=mixed_height both
  have strong:Q < height s N:=by dsimp[a] at sum H;omega
  exact ⟨N,fun k tall=>strong.trans_le (height_mono s tall)⟩

theorem matched_endpoint_approx {x y:ℝ} (unit:y∈Ico (0:ℝ) 1)
    (all_:∀ n,let i:=address y n;i < 2^n ∧ point n i < x ∧ x < point n (i+1)) (n:ℕ):
    let i:=address y (n+1)
    let j:=if bit y n then i+1 else i
    let v:=vertex (n+1) j
    v.1.Coprime v.2 ∧ (v.2:ℝ)^2*|x-point (n+1) j| < 1 ∧
      (if bit y n then x < point (n+1) j else point (n+1) j < x) := by
  let m:=n+1;let i:=address y m
  obtain ⟨fit,L,R⟩:=all_ m
  have det:=coprime_endpoints (oriented m i fit)
  have W:=width m i fit
  let b:ℝ:=(vertex m i).2;let d:ℝ:=(vertex m (i+1)).2
  have bp:0<b:=by dsimp[b];exact_mod_cast positive m i
  have dp:0<d:=by dsimp[d];exact_mod_cast positive m (i+1)
  have span:(point m (i+1)-point m i)*(b*d)=1:=(eq_div_iff (mul_pos bp dp).ne').mp W
  have order:=address_succ unit.1 n
  cases dir:bit y n
  · rw [dir] at order
    simp only [Bool.false_eq_true,if_false,Nat.add_zero] at order ⊢
    have bd:b≤d:=by
      change ((mesh (n+1) (address y (n+1))).b:ℝ)≤(mesh (n+1) (address y (n+1))).d
      rw [order,mesh_left];simp [Box.left]
    have gap:0<x-point m i:=sub_pos.mpr L
    have sq:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bd bp.le) gap.le
    have rest:=mul_pos (sub_pos.mpr R) (mul_pos bp dp)
    refine ⟨det.1,?_,L⟩
    change b^2*|x-point m i| < 1
    rw [abs_of_pos gap];nlinarith only [span,sq,rest]
  · rw [dir] at order
    simp only [Bool.true_eq,if_true] at order ⊢
    have db:d≤b:=by
      change ((mesh (n+1) (address y (n+1))).d:ℝ)≤(mesh (n+1) (address y (n+1))).b
      rw [order,mesh_right];simp [Box.right]
    have gap:0<point m (i+1)-x:=sub_pos.mpr R
    have sq:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left db dp.le) gap.le
    have rest:=mul_pos (sub_pos.mpr L) (mul_pos bp dp)
    refine ⟨det.2,?_,R⟩
    change d^2*|x-point m (i+1)| < 1
    rw [abs_of_neg (sub_neg.mpr R)];nlinarith only [span,sq,rest]

theorem endpoint_approx {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Ico (0:ℝ) 1)
    (fixed:f x=x) (nd:Nondyadic x) (n:ℕ):
    let i:=address x (n+1)
    let j:=if bit x n then i+1 else i
    let v:=vertex (n+1) j
    v.1.Coprime v.2 ∧ (v.2:ℝ)^2*|x-point (n+1) j| < 1 ∧
      (if bit x n then x < point (n+1) j else point (n+1) j < x) :=
  matched_endpoint_approx unit (fixed_interior hf unit fixed nd) n

#print axioms nondyadic_late_bit
#print axioms eventual_height_of_late_bits
#print axioms endpoint_approx
end MinkowskiSeparation.MixedGrowth.Chords

