import AllDyadicNumerators
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection.GlobalReturn

def basicRanks : List (ℕ×ℕ) := [(2,1),(3,3),(4,7),(6,27)]
def foldedRank (n j : ℕ) : ℕ×ℕ := (n,min j (2^n-j))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem first_eight : ∀ n:Fin 9, ∀ j:Fin (2^n.val), 2≤n.val → 2*j.val<2^n.val →
    j.val%2=1 → displacementNumerator n j ≤ 2^(2*n.val/5) → (n.val,j.val)∈basicRanks := by
  decide +kernel

theorem mid_lower {n i : ℕ} (s : seedCell n i) (low : 2*(2*i+1)<2^(n+1)) :
    ((2*i+1:ℕ):ℝ)/2^(n+1)∈Ioo (5/12:ℝ) (3/7) := by
  rw [pow_succ] at low
  rcases s with ⟨a,b⟩|⟨a,b⟩
  · have l : 5*2^(n+1)<12*(2*i+1):=by rw [pow_succ];omega
    have u : 7*(2*i+1)<3*2^(n+1):=by rw [pow_succ];omega
    constructor
    · apply (div_lt_div_iff₀ (by norm_num) (by positivity)).mpr
      exact_mod_cast (show 5*2^(n+1)<(2*i+1)*12 by omega)
    · apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
      exact_mod_cast (show (2*i+1)*7<3*2^(n+1) by omega)
  · omega

theorem lower_global_criterion {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (low : 2*j<2^n) (other : (n,j)∉basicRanks)
    (small : displacementNumerator n j ≤ 2^(2*n/5)) :
    11432464 < n ∧ (∃ x∈Ioo (0:ℝ) (1/2),f x=x ∧ Liouville x) ∧
      ∃ W:Finset ℝ,W.card=9 ∧ ∀ z∈W,z∈Icc (0:ℝ) 1 ∧ f z=z := by
  have js:j<2^n:=by omega
  have late:8<n:=by
    by_contra! early
    exact other (first_eight ⟨n,by omega⟩ ⟨j,js⟩ depth low odd small)
  obtain ⟨m,eq⟩ : ∃ m,n=m+1:=⟨n-1,by omega⟩
  let i:=j/2
  have index:j=2*i+1:=by dsimp[i];omega
  have near_:=small_half_step hf (by omega) odd (by omega) js small
  have fit:i<2^m:=by rw [eq,pow_succ] at js;omega
  rw [eq,index] at near_ low
  have s:=half_step_local hf (show 8 ≤ m by omega) fit near_
  have win:=mid_lower s low
  rw [←index,←eq] at win
  exact small_numerator_forces_nine hf odd win (by rintro h;apply other;rw [h];decide) small

theorem mirrored_displacement {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ} (js : j≤2^n) :
    let h:=2^n-j
    |f ((h:ℝ)/2^n)-(h:ℝ)/2^n|=|f ((j:ℝ)/2^n)-(j:ℝ)/2^n| := by
  let y:=(j:ℝ)/2^n
  have unit:y∈Icc (0:ℝ) 1:=⟨by dsimp[y];positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast js)⟩
  have symm_:=hf.2.2.2.1 y unit
  have e:((2^n-j:ℕ):ℝ)/2^n=1-y:=by rw [Nat.cast_sub js];push_cast;dsimp[y];field_simp
  change |f (((2^n-j:ℕ):ℝ)/2^n)-((2^n-j:ℕ):ℝ)/2^n|=|f y-y|
  rw [e,symm_,show 1-f y-(1-y)= -(f y-y) by ring,abs_neg]

theorem global_small_significand {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j d t : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) (other : foldedRank n j∉basicRanks)
    (od : d%2=1) (small : d≤2^(2*n/5))
    (repr : |f ((j:ℝ)/2^n)-(j:ℝ)/2^n|=(d:ℝ)/2^t) :
    11432464 < n ∧ (∃ x∈Ioo (0:ℝ) (1/2),f x=x ∧ Liouville x) ∧
      ∃ W:Finset ℝ,W.card=9 ∧ ∀ z∈W,z∈Icc (0:ℝ) 1 ∧ f z=z := by
  let h:=2^n-j
  have pow:2^n=4*2^(n-2):=by
    nth_rw 1 [show n=n-2+2 by omega]
    rw [pow_add];ring
  have apply_lower (u : ℕ) (uo : u%2=1) (low : 2*u<2^n) (fr : foldedRank n j=(n,u))
      (val : |f ((u:ℝ)/2^n)-(u:ℝ)/2^n|=(d:ℝ)/2^t) := by
    have ul:u<2^n:=by omega
    have up:0<u:=by omega
    have eq:=all_exact_displacement hf uo depth up ul
    have same:=equal_odd_significands (all_numerator_parity hf uo depth up ul) od (eq.symm.trans val)
    exact lower_global_criterion hf depth uo low (fr ▸ other) (same ▸ small)
  by_cases low:2*j<2^n
  · exact apply_lower j odd low (by unfold foldedRank;rw [min_eq_left (by omega)]) repr
  · have ho:h%2=1:=by dsimp[h];omega
    have hl:2*h<2^n:=by dsimp[h];omega
    exact apply_lower h ho hl (by unfold foldedRank;rw [min_eq_right (by dsimp[h] at *;omega)])
      ((mirrored_displacement hf js.le).trans repr)

theorem ninth_pure_step {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j t : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) (other : foldedRank n j∉basicRanks)
    (pure_ : |f ((j:ℝ)/2^n)-(j:ℝ)/2^n|=1/2^t) :
    11432464 < n ∧ (∃ x∈Ioo (0:ℝ) (1/2),f x=x ∧ Liouville x) ∧
      ∃ W:Finset ℝ,W.card=9 ∧ ∀ z∈W,z∈Icc (0:ℝ) 1 ∧ f z=z :=
  global_small_significand hf depth odd js other (d:=1) (by decide) (Nat.two_pow_pos _) (by simpa using pure_)

#print axioms first_eight
#print axioms global_small_significand
#print axioms ninth_pure_step
end MinkowskiSeparation.Stern

